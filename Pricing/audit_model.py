"""Independent high-precision checks against the original auction payoff.

The program integrates the continuous density and separately adds every
endpoint atom. It does not import the interval verifier or its formula for B.
These checks exercise the model and do not certify a continuum of markets.
"""

import mpmath as mp


mp.mp.dps = 55
M = mp.mpf
INF = mp.inf


def require_close(x, y, label):
    if abs(x-y) > M("1e-43"):
        raise ArithmeticError(f"{label}: {x} != {y}")


def test_market(k, b, a, caps, weights):
    def survival(s):
        return mp.exp(-k*min(s, 1)-b*max(s-1, 0))

    def h(s):
        return s*survival(s)

    def pdf(s):
        return (k if s < 1 else b)*survival(s)

    def integrate(f, cuts):
        pts = sorted(set([M(0), INF] + [M(p) for p in cuts if p > 0]))
        return sum(mp.quad(f, [lo, hi]) for lo, hi in zip(pts, pts[1:]))

    raw = integrate(lambda s: h(a*s)*pdf(s), [1, 1/a])

    def cap_prob(s):
        return sum(w for z, w in zip(caps, weights) if s <= z)

    def realized(s):
        return h(a*s)*cap_prob(a*s)

    # Independent draws from the actual censored law. The density comes
    # from the base variable; an additional sample atom occurs at each cap.
    direct = integrate(lambda s: realized(s)*pdf(s)*cap_prob(s),
                       [1, 1/a] + caps + [z/a for z in caps])
    direct += sum(realized(z)*w*survival(z) for z, w in zip(caps, weights) if z < INF)

    def gain(z):
        if z == INF:
            return M(0)
        return mp.quad(lambda s: (h(a*z)-h(a*s))*pdf(s), [z, INF])

    def lost(z):
        if z == INF:
            return M(0)
        return mp.quad(lambda s: h(a*s)*pdf(s), [z/a, INF])

    table = {z: (gain(z), lost(z)) for z in caps}
    by_pairs = raw
    for z, wz in zip(caps, weights):
        for w, ww in zip(caps, weights):
            s, t = sorted((z, w))
            if t == INF and s == INF:
                change = M(0)
            elif t <= s/a:
                change = table[s][0] + table[t][0]
            else:
                change = table[s][0] - table[s][1]
            by_pairs += wz*ww*change/2
    require_close(direct, by_pairs, "atomic independent caps versus pair expansion")
    return raw/mp.exp(-k), direct/mp.exp(-k)


if __name__ == "__main__":
    a = M("0.763159414455332854515337572305251379115899146968855438")
    k = M("0.7958195594862135192287071244942160056570658885996827256")
    u = M("0.5643823453734898249919150413484039507262224858934724653")
    r, _ = test_market(k, 1/u, a, [INF], [1])
    require_close(r, M("0.6472162110264881884452284685188589447806631239351276421"),
                  "revenue of the uncensored saddle market")
    # At a=1/2 all prices and caps in the equality example are exact binary numbers.
    for market in [(M("0"), M(1)), (M("0.8"), M(1)), (M("0.8"), M("1.8"))]:
        for discount, caps in ((M(1)/2, [M(2), M(4), INF]),
                               (a, [1/a, (1+M("0.00001"))/a**2, INF])):
            r0, r1 = test_market(*market, discount, caps, [M(1)/4, M(1)/4, M(1)/2])
            print("base and independently censored ratios", mp.nstr(r0, 14), mp.nstr(r1, 14))
    print("Direct saddle-market quadrature:", mp.nstr(r, 47))
