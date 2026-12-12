"""Alternative local market certificate using the numerator in the Lean proof.

Certify strict convexity of N-rD in the two hazard rates k,b. On this box
D>0; at the saddle, N-rD vanishes and has zero market gradient. This gives
the local revenue lower bound without exp-moment derivatives or a quotient.
"""
from fractions import Fraction

from verify_integer import AD, roots, subdivide


def cleared_value(a, k, b, reward):
    c = 1 / a
    d = 1 + a
    v = b + a * k
    sample_sale = (-a * k).exp()
    tail_sale = (-k - b * (c - 1)).exp()
    denominator = k * d * d * b * v * v
    body = a * b * v * v * (k.exp() - (1 + d * k) * sample_sale)
    middle = a * sample_sale * k * d * d * b * b * (v + 1)
    tail = a * tail_sale * k * (c*d*b*v*v + v*v - d*d*b*b*(c*v + 1))
    return body + middle + tail - reward * denominator


def verify():
    (a, _, _), reward = roots()

    def positive_definite(k, b):
        def second(i, j):
            hazard_before = AD(k, int(i == 0), int(j == 0))
            hazard_after = AD(b, int(i == 1), int(j == 1))
            return cleared_value(a, hazard_before, hazard_after, reward).xy

        kk, kb, bb = second(0, 0), second(0, 1), second(1, 1)
        return kk.lo > 0 and (kk * bb - kb.square()).lo > 0

    k_range = (Fraction("0.70"), Fraction("0.90"))
    b_range = (Fraction(5, 3), Fraction(2))
    subdivide([(k_range, b_range)], positive_definite, "positive Hessian of N-rD in (k,b)")


if __name__ == "__main__":
    verify()
