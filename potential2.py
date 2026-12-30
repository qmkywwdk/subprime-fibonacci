#!/usr/bin/env python3
"""Stage 2 v2: ratio-aware piecewise-linear potential.

State = (x mod 6, y mod 6, ratio bin for r = y/x).
Phi = a*x + b*y per state; normalized x=1: phi(r) = a + b r.
Step (x,y)->(y,(x+y)/d): r' = (1+r)/(d r), Phi' / x = r*a' + b'(1+r)/d.
Constraint Phi' <= lam * Phi for all r in bin: both sides linear in r,
so check bin endpoints (and asymptotic slope for the top bin).
"""
import numpy as np
from scipy.optimize import linprog

EDGES = [0.0, 0.2, 0.35, 0.5, 0.7, 0.85, 1.0, 1.2, 1.45, 1.75, 2.1, 2.6, 3.2, 4.0, 5.5, 8.0, float("inf")]
NB = len(EDGES) - 1
classes = [(i, j) for i in range(6) for j in range(6)]
states = [(c, k) for c in classes for k in range(NB)]
idx = {s: i for i, s in enumerate(states)}
N = len(states)


def transitions():
    for (rx, ry) in classes:
        s = (rx + ry) % 6
        if s % 2 == 0:
            ds = [2]
        elif s % 3 == 0:
            ds = [3]
        else:
            ds = [1, 5]
        for d in ds:
            next_res = [s] if d == 1 else list(range(6))
            for k in range(NB):
                lo, hi = EDGES[k], EDGES[k + 1]
                # r' = (1+r)/(d r) decreasing in r
                rp_hi = float("inf") if lo == 0 else (1 + lo) / (d * lo)
                rp_lo = 1.0 / d if hi == float("inf") else (1 + hi) / (d * hi)
                for k2 in range(NB):
                    if EDGES[k2] < rp_hi and EDGES[k2 + 1] > rp_lo:
                        for rz in next_res:
                            yield ((rx, ry), k), d, ((ry, rz), k2), lo, hi


TRANS = list(transitions())
print("states", N, "transitions", len(TRANS))


def feasible(lam):
    A, b = [], []
    for cur, d, nxt, lo, hi in TRANS:
        ci, ni = idx[cur], idx[nxt]
        # endpoints: r*a' + b'(1+r)/d - lam*(a + b r) <= 0
        rs = [lo] if hi == float("inf") else [lo, hi]
        for r in rs:
            row = np.zeros(2 * N)
            row[ni] += r
            row[N + ni] += (1 + r) / d
            row[ci] -= lam
            row[N + ci] -= lam * r
            A.append(row); b.append(0.0)
        if hi == float("inf"):
            # asymptotic slope: a' + b'/d - lam*b <= 0
            row = np.zeros(2 * N)
            row[ni] += 1.0
            row[N + ni] += 1.0 / d
            row[N + ci] -= lam
            A.append(row); b.append(0.0)
    res = linprog(c=np.zeros(2 * N), A_ub=np.array(A), b_ub=np.array(b),
                  bounds=[(1.0, None)] * (2 * N), method="highs")
    return res


if __name__ == "__main__":
    for lam in (1.0, 0.99, 0.97, 0.95):
        print(lam, feasible(lam).success)
    lo, hi = 0.8, 1.4
    for _ in range(30):
        mid = (lo + hi) / 2
        if feasible(mid).success:
            hi = mid
        else:
            lo = mid
    print(f"minimal lam approx {hi:.6f}")
