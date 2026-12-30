#!/usr/bin/env python3
"""Stage 2: search for a piecewise-linear potential.

Class = (x mod 6, y mod 6)  [parity + mod 3].  Potential in class c:
Phi_c(x,y) = a_c x + b_c y.  One step: (x,y) -> (y, (x+y)/d) where d is
the divisor (1 = prime step).  Phi(next) <= lam * Phi(cur) for all x,y>0
iff coefficient-wise:
    b_next / d        <= lam * a_cur
    a_next + b_next/d <= lam * b_cur
Allowed d per class (over-approximation, sound for a proof):
  x+y even            -> d = 2 exactly (sum >= 4; small sums are bounded cases)
  x+y odd, sum%3 == 0 -> d = 3 (sum > 3)
  x+y odd, sum%3 != 0 -> d = 1 (prime) or d >= 5 (use d=5 worst case)
Next class: first component residue = y mod 6 known; second component
residue known only when d=1 (sum mod 6 known); otherwise any residue
consistent with parity (d odd => quotient parity free; d=2 => free).
LP: minimize lam subject to constraints, a_c,b_c >= 1 (scale fixing).
"""
import itertools
import numpy as np
from scipy.optimize import linprog

classes = [(i, j) for i in range(6) for j in range(6)]
idx = {c: k for k, c in enumerate(classes)}
N = len(classes)  # variables: a_c (N), b_c (N), lam (1)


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
            if d == 1:
                next_res = [s]
            else:
                next_res = list(range(6))
            for rz in next_res:
                yield (rx, ry), d, (ry, rz)


def solve():
    rows, rhs = [], []
    # variables z = [a (N), b (N), lam]; constraints A z <= 0 form via
    # b_next/d - lam*a_cur <= 0 is bilinear in (lam, a). Fix lam, bisect.
    def feasible(lam):
        A, b = [], []
        for cur, d, nxt in transitions():
            ci, ni = idx[cur], idx[nxt]
            row = np.zeros(2 * N)
            row[N + ni] += 1.0 / d
            row[ci] -= lam
            A.append(row); b.append(0.0)
            row = np.zeros(2 * N)
            row[ni] += 1.0
            row[N + ni] += 1.0 / d
            row[N + ci] -= lam
            A.append(row); b.append(0.0)
        res = linprog(c=np.zeros(2 * N), A_ub=np.array(A), b_ub=np.array(b),
                      bounds=[(1.0, None)] * (2 * N), method="highs")
        return res

    lo, hi = 0.5, 2.0
    print("feasible at lam=1.0:", feasible(1.0).success)
    print("feasible at lam=0.99:", feasible(0.99).success)
    for _ in range(40):
        mid = (lo + hi) / 2
        if feasible(mid).success:
            hi = mid
        else:
            lo = mid
    print(f"minimal lam approx {hi:.6f}")
    res = feasible(hi)
    if res.success:
        a, b = res.x[:N], res.x[N:]
        for c in classes:
            print(c, f"a={a[idx[c]]:.4f} b={b[idx[c]]:.4f}")


if __name__ == "__main__":
    solve()
