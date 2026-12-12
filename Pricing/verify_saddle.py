"""Rigorous ball-arithmetic checks for the candidate one-sample pricing saddle.

Requires python-flint 0.9.0 (FLINT/Arb). All subdivision endpoints and all
constants used for decisions are rational. No optimizer is used here.
"""

from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from flint import arb, arb_series, ctx, fmpq


ctx.prec = 112
ctx.cap = 3
CENTER = tuple(map(Q, ("0.76315941445533285452", "0.79581955948621351923",
                       "0.56438234537348982499")))
RADIUS = Q(1, 10**16)
INVERSE = (("-0.636281", "0.386393", "0.528386"),
           ("0.386393", "2.570998", "0.019349"),
           ("0.528386", "0.019349", "3.118649"))
LOCAL_A = (Q("0.71"), Q("0.82"))
LOCAL_K = (Q("0.70"), Q("0.90"))
LOCAL_U = (Q("0.50"), Q("0.60"))


def ball(x):
    if isinstance(x, arb):
        return x
    x = Q(x)
    return arb(fmpq(x.numerator, x.denominator))


def span(left, right):
    return ball(left).union(ball(right))


def moment_at(n, q):
    # Integral of x^n exp(-q x) on [0,1], including q=0.
    return (-q).hypgeom_1f1(n+1, n+2) / (n+1)


def moment(n, q):
    # Monotonicity avoids interval cancellation on wide q-balls.
    return moment_at(n, q.upper()).union(moment_at(n, q.lower()))


def first_moment(q):
    if not isinstance(q, arb_series):
        return moment(1, q)
    delta = arb_series([0, q[1], q[2]], prec=3)
    return moment(1, q[0]) - moment(2, q[0])*delta + moment(3, q[0])*delta**2/2


def revenue(a, k, u):
    """Ratio for B; u=1/b. The value at u=0 is the market capped at one."""
    d = 1+a
    v = 1+a*k*u
    body = a * k.exp() * k * first_moment(d*k)
    tail = a * (-a*k).exp() * (1/v + u/v**2)
    t = 1/a-1
    if isinstance(u, arb) and u.contains(0):
        if u.upper() <= 0:
            fade = arb(0)
        else:
            fade = arb(0).union((-t.lower()/u.upper()).exp())
        fade = (-k).exp() * fade
    else:
        fade = (-k-t/u).exp()
    return body + tail + a*fade*(1/(a*d) + u/d**2 - 1/(a*v) - u/v**2)


def directional(x, v):
    args = [arb_series([p, step], prec=3) for p, step in zip(x, v)]
    return revenue(*args)


DIRECTIONS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def derivatives(x):
    axes = [directional(x, d) for d in DIRECTIONS]
    matrix = [[arb(0) for _ in x] for _ in x]
    for i in range(3):
        matrix[i][i] = 2*axes[i][2]
    for i, j in combinations(range(3), 2):
        d = tuple(int(s in (i, j)) for s in range(3))
        off = directional(x, d)[2] - axes[i][2] - axes[j][2]
        matrix[i][j] = matrix[j][i] = off
    return [v[1] for v in axes], matrix


def stationary():
    center = tuple(map(ball, CENTER))
    box = tuple(span(c-RADIUS, c+RADIUS) for c in CENTER)
    grad, _ = derivatives(center)
    _, hess = derivatives(box)
    inv = [[ball(v) for v in row] for row in INVERSE]
    residual = arb(0)
    for row in inv:
        residual = residual.max(sum(x*y for x, y in zip(row, grad)).abs_upper())
    norms = []
    for i in range(3):
        norms.append(sum((int(i == j) - sum(inv[i][k]*hess[k][j] for k in range(3))).abs_upper()
                         for j in range(3)))
    norm = norms[0].max(norms[1]).max(norms[2])
    if not (norm < 1 and residual + norm*ball(RADIUS) < ball(RADIUS)):
        raise ArithmeticError("The stationary box failed the contraction test")
    value = revenue(*box)
    if not (value > ball("0.64721621102648") and value < ball("0.64721621102650")):
        raise ArithmeticError("The root value is outside the stated enclosure")
    print("stationary root: residual", residual, "contraction", norm,
          "revenue", value, flush=True)
    return box, value


def gain_ratio(a, w):
    # w=b*z. On z>=1/a both the rational factor and exponential are increasing in w.
    d = 1+a
    return ((1/a-a)*w).exp() * (a*a*d*w-a) / (d*w+a)


def gain_tail(a, u, z):
    d = 1+a
    j = ((2-d*z)/u).exp() * (a*a*z/d - a*u/d**2)
    t = ((2-(1+1/a)*z)/u).exp() * (z/d + a*u/d**2)
    return j, t


def loss_bound(a, u):
    if u.upper() <= ball("0.601"):
        # The separate inequality in verify() establishes this entire branch.
        return arb(0)
    ell = arb(0)
    for z in (1/a**2, 1/a):
        j, t = gain_tail(a, u, z)
        den = t+ell
        if not den > 0:
            return None
        ell -= (t-j+2*ell).nonnegative_part()**2/(4*den)
    return ell


def bisect(box, index):
    left, right = box[index]
    middle = (left + right)/2
    for part in ((left, middle), (middle, right)):
        yield box[:index] + (part,) + box[index+1:]


def check_boxes(initial, test, name):
    queue = list(initial)
    count = Counter()
    while queue:
        box = queue.pop()
        if test(box):
            count["proved"] += 1
            continue
        index = max(range(len(box)), key=lambda i: box[i][1]-box[i][0])
        if box[index][1]-box[index][0] < Q(1, 10**12):
            raise ArithmeticError(f"{name} unresolved on {box}")
        count["split"] += 1
        queue.extend(bisect(box, index))
    print(name, dict(count), flush=True)


def centered_market(a, k, u):
    # a already lies in a 2e-16 interval. Bound the two market-coordinate
    # variations by first derivatives throughout the convex box.
    mid = revenue(a, k.mid(), u.mid())
    x = (a, k, u)
    error = sum(directional(x, v)[1].abs_upper()*radius for v, radius in
                ((DIRECTIONS[1], k.rad()), (DIRECTIONS[2], u.rad())))
    return mid + arb(0, error)


def verify():
    (a, k, u), value = stationary()
    if not (gain_ratio(a, 1/a/ball("0.601")) > 1 and gain_ratio(a, 1/a**3) > 1):
        raise ArithmeticError("A censor threshold failed the gain/loss inequality")

    def local_market(box):
        bk, bu = (span(*pair) for pair in box)
        point = (a, bk, bu)
        kk = directional(point, DIRECTIONS[1])[2]
        uu = directional(point, DIRECTIONS[2])[2]
        ku = directional(point, (0, 1, 1))[2]-kk-uu
        return kk > 0 and 4*kk*uu-ku**2 > 0

    check_boxes([(LOCAL_K, LOCAL_U)], local_market, "strict market convexity")
    check_boxes([(LOCAL_A,)], lambda box: directional((span(*box[0]), k, u),
                DIRECTIONS[0])[2] < 0, "strict discount concavity")

    def upper(box):
        return revenue(span(*box[0]), k, u) < value.lower()

    # For multipliers <=1/8 the ratio is <=a*(exp(k)+u)<1/2.
    if not (k.exp()+u)/8 < value.lower():
        raise ArithmeticError("The small-discount upper bound exceeds the root value")
    check_boxes([((Q(1, 8), LOCAL_A[0]),), ((LOCAL_A[1], Q(1)),)], upper,
                "fixed market, remaining discounts")

    def lower(box):
        bk, bu = (span(*pair) for pair in box)
        loss = loss_bound(a, bu)
        if loss is None:
            return False
        adjustment = (-bk).exp()*loss
        if revenue(a, bk, bu) + adjustment > value.upper():
            return True
        return bu > 0 and centered_market(a, bk, bu) + adjustment > value.upper()

    outside = [((Q(0), LOCAL_K[0]), (Q(0), Q(1))),
               ((LOCAL_K[1], Q(1)), (Q(0), Q(1))),
               (LOCAL_K, (Q(0), LOCAL_U[0])), (LOCAL_K, (LOCAL_U[1], Q(1)))]
    check_boxes(outside, lower, "all remaining markets with censor penalty")
    print("All interval inequalities proved.", flush=True)


if __name__ == "__main__":
    verify()
