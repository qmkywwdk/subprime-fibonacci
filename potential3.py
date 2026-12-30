#!/usr/bin/env python3
"""Stage 2 v3: finer modulus classes (x mod m, y mod m), linear potential
Phi = a_c x + b_c y, coefficient-wise constraints (as v1) but quotient
residues constrained by modulus: (x+y)/d mod m has d possibilities."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy import sparse


def solve(m):
    classes = [(i, j) for i in range(m) for j in range(m)]
    idx = {c: k for k, c in enumerate(classes)}
    N = len(classes)

    def transitions():
        for (rx, ry) in classes:
            s = (rx + ry) % m
            if s % 2 == 0:
                ds = [2]
            elif s % 3 == 0:
                ds = [3]
            else:
                ds = [1, 5]
            for d in ds:
                if d == 1:
                    next_res = [s]
                else:
                    # q = (x+y)/d, x+y = s mod m, x+y = d q
                    next_res = [q for q in range(m) if (d * q) % m == s]
                for rz in next_res:
                    yield (rx, ry), d, (ry, rz)

    trans = list(transitions())

    def feasible(lam):
        rows, cols, vals, b = [], [], [], []
        r = 0
        for cur, d, nxt in trans:
            ci, ni = idx[cur], idx[nxt]
            for col, v in ((N + ni, 1.0 / d), (ci, -lam)):
                rows.append(r); cols.append(col); vals.append(v)
            b.append(0.0); r += 1
            for col, v in ((ni, 1.0), (N + ni, 1.0 / d), (N + ci, -lam)):
                rows.append(r); cols.append(col); vals.append(v)
            b.append(0.0); r += 1
        A = sparse.csr_matrix((vals, (rows, cols)), shape=(r, 2 * N))
        return linprog(c=np.zeros(2 * N), A_ub=A, b_ub=np.array(b),
                       bounds=[(1.0, None)] * (2 * N), method="highs")

    lo, hi = 0.8, 1.45
    for _ in range(25):
        mid = (lo + hi) / 2
        if feasible(mid).success:
            hi = mid
        else:
            lo = mid
    print(f"m={m} classes={N} transitions={len(trans)} minimal lam approx {hi:.6f}")


if __name__ == "__main__":
    for m in [int(x) for x in sys.argv[1:]] or [6, 12, 24]:
        solve(m)
