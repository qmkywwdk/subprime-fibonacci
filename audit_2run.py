#!/usr/bin/env python3
"""Independent re-implementation of the Cairn Commons C-153 box enumeration
(no 2-even-term cycle), from the claim description only.

F = det(I - H(g) M(r,s) H(h) M(p,q)), M(p,q) as stated.
Variables: h in T=[-1/512,1/256] (k>=8), g in T or (-1/2)^j j=1..7,
reciprocal divisors in {1} u {1/p: odd prime p<53} u [0,1/53].
Retain box iff corner values of F straddle/include 0 (multilinear).
"""
from fractions import Fraction as Fr
import itertools


def M(alpha, beta):
    # M(p,q) with alpha=1/p, beta=1/q:
    # [[2p+2q+4, q+2-2p],[2q-p-2, q+p-1]]/(3pq)
    # entry00 = (2/q + 2/p + 4/(pq))/3 = (2 beta + 2 alpha + 4 alpha beta)/3
    # entry01 = (1/p + 2/(pq) - 2/q)/3 = (alpha + 2 alpha beta - 2 beta)/3
    # entry10 = (2/q - 1/p - 2/(pq))/3 = (2 beta - alpha - 2 alpha beta)/3
    # entry11 = (1/p + 1/q - 1/(pq))/3 = (alpha + beta - alpha beta)/3
    return ((2*beta + 2*alpha + 4*alpha*beta)/3,
            (alpha + 2*alpha*beta - 2*beta)/3,
            (2*beta - alpha - 2*alpha*beta)/3,
            (alpha + beta - alpha*beta)/3)


def F(h, g, a1, b1, a2, b2):
    # A = H(g) M(r,s) H(h) M(p,q); a1=1/p,b1=1/q,a2=1/r,b2=1/s
    m1 = M(a1, b1); m2 = M(a2, b2)
    # H(h) M1: scale second row by h
    hm1 = (m1[0], m1[1], h*m1[2], h*m1[3])
    # M2 @ hm1
    A00 = m2[0]*hm1[0] + m2[1]*hm1[2]
    A01 = m2[0]*hm1[1] + m2[1]*hm1[3]
    A10 = g*(m2[2]*hm1[0] + m2[3]*hm1[2])
    A11 = g*(m2[2]*hm1[1] + m2[3]*hm1[3])
    return (1-A00)*(1-A11) - A01*A10


def main():
    primes = [3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    recip_opts = [(Fr(1), Fr(1), "1")] + [(Fr(1,p), Fr(1,p), f"1/{p}") for p in primes] \
        + [(Fr(0), Fr(1,53), "[0,1/53]")]
    T = (Fr(-1,512), Fr(1,256), "T")
    g_opts = [T] + [(Fr(-1,2)**j, Fr(-1,2)**j, f"j={j}") for j in range(1,8)]
    survivors = []
    total = 0
    for g in g_opts:
        for opts in itertools.product(recip_opts, repeat=4):
            total += 1
            # float prefilter with margin, exact confirm
            fvals = []
            for h in (float(T[0]), float(T[1])):
                for gv in {float(g[0]), float(g[1])}:
                    for combo in itertools.product(*[(float(o[0]), float(o[1])) for o in opts]):
                        fvals.append(float(F(Fr(h).limit_denominator(10**9), Fr(gv).limit_denominator(10**9),
                                             *[Fr(c).limit_denominator(10**9) for c in combo])))
            if min(fvals) > 1e-9 or max(fvals) < -1e-9:
                continue
            vals = []
            for h in (T[0], T[1]):
                for gv in {g[0], g[1]}:
                    for combo in itertools.product(*[(o[0], o[1]) for o in opts]):
                        vals.append(F(h, gv, *combo))
            if min(vals) <= 0 <= max(vals):
                survivors.append((g[2], tuple(o[2] for o in opts)))
    print("total boxes", total)
    print("survivors", len(survivors))
    for s in survivors:
        print(s)


if __name__ == "__main__":
    main()
