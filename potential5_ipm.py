#!/usr/bin/env python3
"""Stage 2 v5: modulus classes with full small-prime divisor logic.
If s=(x+y) mod m is divisible by small prime p (and no smaller),
divisor is exactly p. If coprime to all small primes dividing m,
divisor is 1 or >= next prime."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy import sparse

SMALL = [2, 3, 5, 7, 11, 13]


def solve(m, primes):
    classes = [(i, j) for i in range(m) for j in range(m)]
    idx = {c: k for k, c in enumerate(classes)}
    N = len(classes)
    nxt_prime = next(p for p in SMALL if p not in primes)
    trans = []
    for (rx, ry) in classes:
        s = (rx + ry) % m
        ds = None
        for p in primes:
            if s % p == 0:
                ds = [p]
                break
        if ds is None:
            ds = [1, nxt_prime]
        for d in ds:
            next_res = [s] if d == 1 else [q for q in range(m) if (d * q) % m == s]
            for rz in next_res:
                trans.append(((rx, ry), d, (ry, rz)))
    print(f"m={m} classes={N} transitions={len(trans)}", flush=True)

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
                       bounds=[(1.0, None)] * (2 * N), method="highs-ipm")

    lo, hi = 0.8, 1.45
    for _ in range(20):
        mid = (lo + hi) / 2
        if feasible(mid).success:
            hi = mid
        else:
            lo = mid
    print(f"m={m} primes={primes} minimal lam approx {hi:.6f}", flush=True)


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "210":
        solve(210, [2, 3, 5, 7])
    elif len(sys.argv) > 1 and sys.argv[1] == "60":
        solve(60, [2, 3, 5])
    else:
        solve(30, [2, 3, 5])
