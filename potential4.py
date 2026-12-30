#!/usr/bin/env python3
"""Stage 2 round 2: k-step potential. Phi after k steps <= lam^k Phi,
coefficient-wise through the product matrix of the k steps."""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy import sparse


def solve(m, k):
    classes = [(i, j) for i in range(m) for j in range(m)]
    idx = {c: i for i, c in enumerate(classes)}
    N = len(classes)

    def step_transitions(cur):
        rx, ry = cur
        s = (rx + ry) % m
        if s % 2 == 0:
            ds = [2]
        elif s % 3 == 0:
            ds = [3]
        else:
            ds = [1, 5]
        for d in ds:
            next_res = [s] if d == 1 else [q for q in range(m) if (d * q) % m == s]
            for rz in next_res:
                yield d, (ry, rz)

    # enumerate k-step paths: (start, end, matrix P with (x_k,y_k)^T = P (x,y)^T)
    paths = []

    def walk(start, cur, P, depth):
        if depth == k:
            paths.append((start, cur, P))
            return
        for d, nxt in step_transitions(cur):
            M = np.array([[0.0, 1.0], [1.0 / d, 1.0 / d]])
            walk(start, nxt, M @ P, depth + 1)

    for c in classes:
        walk(c, c, np.eye(2), 0)
    print(f"m={m} k={k} paths={len(paths)}", flush=True)

    def feasible(lam):
        rows, cols, vals, b = [], [], [], []
        r = 0
        lk = lam ** k
        for start, end, P in paths:
            ci, ni = idx[start], idx[end]
            # (a',b') P <= lk (a,b): two component constraints
            for comp in range(2):
                for col, v in ((ni, P[0, comp]), (N + ni, P[1, comp]),
                               ((ci if comp == 0 else N + ci), -lk)):
                    rows.append(r); cols.append(col); vals.append(v)
                b.append(0.0); r += 1
        A = sparse.csr_matrix((vals, (rows, cols)), shape=(r, 2 * N))
        return linprog(c=np.zeros(2 * N), A_ub=A, b_ub=np.array(b),
                       bounds=[(1.0, None)] * (2 * N), method="highs")

    lo, hi = 0.8, 1.45
    for _ in range(22):
        mid = (lo + hi) / 2
        if feasible(mid).success:
            hi = mid
        else:
            lo = mid
    print(f"m={m} k={k} minimal lam approx {hi:.6f}", flush=True)


if __name__ == "__main__":
    m = int(sys.argv[1]); k = int(sys.argv[2])
    solve(m, k)
