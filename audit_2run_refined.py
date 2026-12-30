#!/usr/bin/env python3
"""Float prefilter + exact confirm for C-153 box enumeration."""
from fractions import Fraction as Fr
import itertools


def Mf(a, b):
    return ((2*b + 2*a + 4*a*b)/3, (a + 2*a*b - 2*b)/3,
            (2*b - a - 2*a*b)/3, (a + b - a*b)/3)


def Ff(h, g, a1, b1, a2, b2):
    m1 = Mf(a1, b1); m2 = Mf(a2, b2)
    hm = (m1[0], m1[1], h*m1[2], h*m1[3])
    A00 = m2[0]*hm[0] + m2[1]*hm[2]
    A01 = m2[0]*hm[1] + m2[1]*hm[3]
    A10 = g*(m2[2]*hm[0] + m2[3]*hm[2])
    A11 = g*(m2[2]*hm[1] + m2[3]*hm[3])
    return (1-A00)*(1-A11) - A01*A10


def Mex(a, b):
    return ((2*b + 2*a + 4*a*b)/3, (a + 2*a*b - 2*b)/3,
            (2*b - a - 2*a*b)/3, (a + b - a*b)/3)


def Fex(h, g, a1, b1, a2, b2):
    m1 = Mex(a1, b1); m2 = Mex(a2, b2)
    hm = (m1[0], m1[1], h*m1[2], h*m1[3])
    A00 = m2[0]*hm[0] + m2[1]*hm[2]
    A01 = m2[0]*hm[1] + m2[1]*hm[3]
    A10 = g*(m2[2]*hm[0] + m2[3]*hm[2])
    A11 = g*(m2[2]*hm[1] + m2[3]*hm[3])
    return (1-A00)*(1-A11) - A01*A10


def main():
    primes = [3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    recip = [(Fr(1), Fr(1), "1")] + [(Fr(1,p), Fr(1,p), f"1/{p}") for p in primes] \
        + [(Fr(0), Fr(1,53), "[0,1/53]")]
    T = (Fr(-1,512), Fr(1,256), "T")
    g_opts = [T] + [(Fr(-1,2)**j, Fr(-1,2)**j, f"j={j}") for j in range(1,8)]
    h_opts = [(Fr(-1,2)**k, Fr(-1,2)**k, f"k={k}") for k in range(8,13)] + \
        [(Fr(-1,8192), Fr(1,16384), "tail")]
    survivors, total, pre = [], 0, 0
    for h_opt in h_opts:
     for g in g_opts:
        for opts in itertools.product(recip, repeat=4):
            total += 1
            fvals = [Ff(h, gv, *combo)
                     for h in {float(h_opt[0]), float(h_opt[1])}
                     for gv in {float(g[0]), float(g[1])}
                     for combo in itertools.product(*[(float(o[0]), float(o[1])) for o in opts])]
            if min(fvals) > 1e-9 or max(fvals) < -1e-9:
                continue
            pre += 1
            vals = [Fex(h, gv, *combo)
                    for h in {h_opt[0], h_opt[1]}
                    for gv in {g[0], g[1]}
                    for combo in itertools.product(*[(o[0], o[1]) for o in opts])]
            if min(vals) <= 0 <= max(vals):
                survivors.append((h_opt[2], g[2], tuple(o[2] for o in opts)))
    print("total", total, "prefilter survivors", pre, "exact survivors", len(survivors))
    for s in survivors:
        print(s)


if __name__ == "__main__":
    main()
