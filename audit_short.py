#!/usr/bin/env python3
"""Short-run audit: k,j in 1..7 (exact h,g), reciprocal divisor options
{1} u {1/p: odd prime p<53} u [0,1/53]. Corner test, numpy vectorized,
exact rational confirmation of survivors."""
import itertools
from fractions import Fraction as Fr
import numpy as np
from audit_2run_fast import Fex


def F_np(h, g, a1, b1, a2, b2):
    def M(a, b):
        return ((2*b+2*a+4*a*b)/3, (a+2*a*b-2*b)/3,
                (2*b-a-2*a*b)/3, (a+b-a*b)/3)
    m1 = M(a1, b1); m2 = M(a2, b2)
    hm = (m1[0], m1[1], h*m1[2], h*m1[3])
    A00 = m2[0]*hm[0] + m2[1]*hm[2]
    A01 = m2[0]*hm[1] + m2[1]*hm[3]
    A10 = g*(m2[2]*hm[0] + m2[3]*hm[2])
    A11 = g*(m2[2]*hm[1] + m2[3]*hm[3])
    return (1-A00)*(1-A11) - A01*A10


def main():
    primes = [3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    opts = [(1.0, 1.0, "1")] + [(1/p, 1/p, f"1/{p}") for p in primes] \
        + [(0.0, 1/53, "[0,1/53]")]
    lo = np.array([o[0] for o in opts]); hi = np.array([o[1] for o in opts])
    # all 16^4 combos, corner values via lo/hi choices per position
    idx = np.indices((16, 16, 16, 16)).reshape(4, -1)
    survivors = []
    total = 0
    for k in range(1, 8):
        for j in range(1, 8):
            h = (-0.5) ** k; g = (-0.5) ** j
            total += idx.shape[1]
            mn = np.full(idx.shape[1], np.inf)
            mx = np.full(idx.shape[1], -np.inf)
            for corner in itertools.product([0, 1], repeat=4):
                vals = [ (hi if c else lo)[idx[i]] for i, c in enumerate(corner)]
                F = F_np(h, g, *vals)
                mn = np.minimum(mn, F); mx = np.maximum(mx, F)
            cand = np.nonzero((mn <= 1e-12) & (mx >= -1e-12))[0]
            for c in cand:
                survivors.append((k, j, tuple(opts[idx[i][c]][2] for i in range(4))))
    print("total boxes", total, "float survivors", len(survivors))
    # exact confirmation
    def parse(s):
        if s == "1": return (Fr(1), Fr(1))
        if s == "[0,1/53]": return (Fr(0), Fr(1, 53))
        p = int(s[2:]); return (Fr(1, p), Fr(1, p))
    exact = []
    for k, j, names in survivors:
        h = Fr(-1, 2) ** k; g = Fr(-1, 2) ** j
        o = [parse(s) for s in names]
        vals = [Fex(h, g, *combo) for combo in itertools.product(*o)]
        if min(vals) <= 0 <= max(vals):
            exact.append((k, j, names))
    print("exact survivors", len(exact))
    for s in exact:
        print(s)


if __name__ == "__main__":
    main()
