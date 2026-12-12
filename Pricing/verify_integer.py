"""Independent certificate replay using only Python integer and fraction arithmetic.

Real endpoints are stored as signed integers in units of 2^-96. Derivatives
use two independent directions (including the diagonal) and the chain rule.
No FLINT, floating point, optimizer, special-function library or finite
differences enter any of the decisions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


S = 1 << 96


def ceildiv(x, y):
    return -((-x) // y)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        if isinstance(other, AD):
            return NotImplemented
        y = enclosure(other)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, AD):
            return NotImplemented
        y = enclosure(other)
        p = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return I(min(p)//S, ceildiv(max(p), S))

    __rmul__ = __mul__

    def inv(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        return I((S*S)//self.hi, ceildiv(S*S, self.lo))

    def __truediv__(self, other):
        if isinstance(other, AD):
            return NotImplemented
        return self * enclosure(other).inv()

    def __rtruediv__(self, other):
        return self.inv() * other

    def square(self):
        low = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        high = max(abs(self.lo), abs(self.hi))
        return I(low*low//S, ceildiv(high*high, S))

    def exp(self):
        return I(exp_point(self.lo).lo, exp_point(self.hi).hi)

    def positive_part(self):
        return I(max(0, self.lo), max(0, self.hi))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def midrad(self):
        mid = (self.lo+self.hi)//2
        return I(mid, mid), I(0, self.hi-mid)


def enclosure(x):
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x*S, x*S)
    t = Q(x)*S
    return I(t.numerator//t.denominator, ceildiv(t.numerator, t.denominator))


def box(l, r):
    return I(enclosure(l).lo, enclosure(r).hi)


def horner(coeffs, x):
    h = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        h = c + x*h
    return h


# Taylor on |x| <= 1/8; exp(1/8) < 2. For the moment series |q| <= 3,
# exp(3) < 27 follows from e < 3. Each remainder is under one grid unit.
EXP_COEFF = [enclosure(Q(1, factorial(j))) for j in range(25)]
MOM_COEFF = {n: [enclosure(Q((-1)**j, factorial(j)*(j+n+1)))
                 for j in range(49)] for n in (1, 2, 3)}
if not Q(2, 8**25*factorial(25)) < Q(1,S) or not Q(27*3**49,factorial(49)) < Q(1,S):
    raise ArithmeticError("increase polynomial degree at this precision")


@lru_cache(maxsize=20000)
def exp_point(q):
    if q <= -96*S:
        return I(0, 1)  # e > 2.
    shifts = 0
    while abs(q) > (S//8) * (1 << shifts):
        shifts += 1
    den = 1 << shifts
    p = horner(EXP_COEFF, I(q//den, ceildiv(q,den))) + I(-1,1)
    for _ in range(shifts):
        p = p.square()
    return p


@lru_cache(maxsize=20000)
def moment_point(n, q):
    if abs(q) > 3*S:
        raise ArithmeticError("moment outside the Taylor remainder domain")
    return horner(MOM_COEFF[n], I(q,q)) + I(-1,1)


def moment(n, x):
    return I(moment_point(n,x.hi).lo, moment_point(n,x.lo).hi)


class AD:
    __slots__ = ("v","x","y","xy")

    def __init__(self, v, x=0, y=0, xy=0):
        self.v, self.x, self.y, self.xy = map(enclosure,(v,x,y,xy))

    def __add__(self, y):
        y = y if isinstance(y,AD) else AD(y)
        return AD(self.v+y.v,self.x+y.x,self.y+y.y,self.xy+y.xy)

    __radd__ = __add__

    def __neg__(self):
        return AD(-self.v,-self.x,-self.y,-self.xy)

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        y = y if isinstance(y,AD) else AD(y)
        return AD(self.v*y.v,self.x*y.v+self.v*y.x,self.y*y.v+self.v*y.y,
                  self.xy*y.v+self.x*y.y+self.y*y.x+self.v*y.xy)

    __rmul__ = __mul__

    def compose(self, v, first, second):
        return AD(v,first*self.x,first*self.y,second*self.x*self.y+first*self.xy)

    def inv(self):
        t = self.v.inv()
        return self.compose(t,-t.square(),2*t*t.square())

    def __truediv__(self, y):
        return self*(y.inv() if isinstance(y,AD) else enclosure(y).inv())

    def __rtruediv__(self, y):
        return self.inv()*y

    def exp(self):
        e = self.v.exp()
        return self.compose(e,e,e)

    def square(self):
        return self.compose(self.v.square(),2*self.v,enclosure(2))


def ratio(a,k,u):
    d, v = 1+a, 1+a*k*u
    q = d*k
    if isinstance(q,AD):
        m = q.compose(moment(1,q.v),-moment(2,q.v),moment(3,q.v))
    else:
        m = moment(1,q)
    t = 1/a-1
    if isinstance(u,I) and u.lo == 0:
        high = ((-I(t.lo,t.lo))/I(u.hi,u.hi)).exp().hi if u.hi else 0
        fade = (-k).exp()*I(0,high)
    else:
        fade = (-k-t/u).exp()
    return (a*k*k.exp()*m + a*(-a*k).exp()*(1/v+u/v.square())
            + a*fade*(1/(a*d)+u/d.square()-1/(a*v)-u/v.square()))


def jet(p,i,j):
    return ratio(*(AD(v,int(t==i),int(t==j)) for t,v in enumerate(p)))


def prove(test, label):
    if not test:
        raise ArithmeticError(label)


def roots():
    c = tuple(map(Q,("0.76315941445533285452","0.79581955948621351923","0.56438234537348982499")))
    eps = Q(1,10**16)
    p = tuple(box(t-eps,t+eps) for t in c)
    m = tuple(map(enclosure,c))
    A = [[enclosure(t) for t in row.split()] for row in
         ("-0.636281 0.386393 0.528386","0.386393 2.570998 0.019349","0.528386 0.019349 3.118649")]
    grad = [jet(m,i,i).x for i in range(3)]
    H = [[jet(p,i,j).xy for j in range(3)] for i in range(3)]
    shift = max(sum(A[i][k]*grad[k] for k in range(3)).mag() for i in range(3))
    norm = max(sum((int(i==j)-sum(A[i][k]*H[k][j] for k in range(3))).mag()
                   for j in range(3)) for i in range(3))
    prove(norm < S and Q(shift,S)+Q(norm,S)*eps < eps,"contraction")
    v = ratio(*p)
    prove(v.lo > enclosure("0.64721621102648").hi and v.hi < enclosure("0.64721621102650").lo,"root value")
    return p,v


def gain_ratio(a,w):
    return ((1/a-a)*w).exp()*(a.square()*(1+a)*w-a)/((1+a)*w+a)


def penalty(a,u):
    if Q(u.hi,S) <= Q(601,1000):
        return enclosure(0)
    if u.lo <= 0:
        return None
    d = 1+a
    ell = enclosure(0)
    for z in (1/a.square(),1/a):
        j = ((2-d*z)/u).exp()*(a.square()*z/d-a*u/d.square())
        t = ((2-(1+1/a)*z)/u).exp()*(z/d+a*u/d.square())
        if (t+ell).lo <= 0:
            return None
        ell = ell - (t-j+2*ell).positive_part().square()/(4*(t+ell))
    return ell


def subdivide(rectangles, good, label):
    count = 0
    pending = list(rectangles)
    while pending:
        rect = pending.pop()
        if good(*(box(l,r) for l,r in rect)):
            count += 1
            continue
        i = max(range(len(rect)),key=lambda i:rect[i][1]-rect[i][0])
        l,r = rect[i]
        prove(r-l > Q(1,10**10), f"{label}: unresolved rectangle {rect}")
        mid = (l+r)/2
        for part in ((l,mid),(mid,r)):
            pending.append(rect[:i]+(part,)+rect[i+1:])
    print(label,count,flush=True)


def verify():
    (a,k,u), value = roots()
    print("Unique root and revenue enclosure passed",flush=True)
    prove(gain_ratio(a,1/(a*enclosure("0.601"))).lo>S and gain_ratio(a,1/(a*a*a)).lo>S,"tail thresholds")
    prove(((k.exp()+u)/8).hi<value.lo,"very small prices")
    K = (Q(".70"),Q(".90"))
    U = (Q(".50"),Q(".60"))
    A = (Q(".71"),Q(".82"))
    def convexity(y,z):
        p = (a,y,z)
        h11, h12, h22 = (jet(p,i,j).xy for i,j in ((1,1),(1,2),(2,2)))
        return h11.lo>0 and (h11*h22-h12.square()).lo>0
    subdivide([(K,U)],convexity,"market Hessian")
    subdivide([(A,)],lambda t:jet((t,k,u),0,0).xy.hi<0,"discount curvature")
    subdivide([((Q(1,8),A[0]),),((A[1],Q(1)),)],lambda t:ratio(t,k,u).hi<value.lo,"outer discounts")
    def market(y,z):
        loss = penalty(a,z)
        if loss is None:
            return False
        correction = (-y).exp()*loss
        if (ratio(a,y,z)+correction).lo>value.hi:
            return True
        if z.lo<=0:
            return False
        ym,yr = y.midrad()
        zm,zr = z.midrad()
        variation = jet((a,y,z),1,2)
        error = I(0,variation.x.mag())*yr+I(0,variation.y.mag())*zr
        return (ratio(a,ym,zm)+correction).lo-error.hi>value.hi
    outside = [((Q(0),K[0]),(Q(0),Q(1))),((K[1],Q(1)),(Q(0),Q(1))),
               (K,(Q(0),U[0])),(K,(U[1],Q(1)))]
    subdivide(outside,market,"all outer markets with censor loss")
    print("All integer interval certificates passed.",flush=True)


if __name__ == "__main__":
    verify()
