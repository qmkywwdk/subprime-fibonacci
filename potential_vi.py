#!/usr/bin/env python3
"""Value-iteration solver for potential LP feasibility at given lambda.
Weights w=(a_c,b_c); constraints b_next/d <= lam a_cur,
a_next + b_next/d <= lam b_cur. Multiplicative updates on violations."""
import sys
import numpy as np

SMALL = [2, 3, 5, 7, 11, 13, 17]


def transitions(m, primes):
    nxt_prime = next(p for p in SMALL if p not in primes)
    cur, nxt, dd = [], [], []
    for rx in range(m):
        for ry in range(m):
            s = (rx + ry) % m
            ds = None
            for p in primes:
                if s % p == 0:
                    ds = [p]
                    break
            if ds is None:
                ds = [1, nxt_prime]
            ci = rx * m + ry
            for d in ds:
                next_res = [s] if d == 1 else [q for q in range(m) if (d * q) % m == s]
                for rz in next_res:
                    cur.append(ci); nxt.append(ry * m + rz); dd.append(d)
    return np.array(cur), np.array(nxt), np.array(dd, dtype=float)


def feasible(m, primes, lam, iters=4000):
    cur, nxt, dd = transitions(m, primes)
    N = m * m
    a = np.ones(N); b = np.ones(N)
    for it in range(iters):
        # required a_cur >= b_next/(d lam); b_cur >= (a_next+b_next/d)/lam
        req_a = np.zeros(N); req_b = np.zeros(N)
        np.maximum.at(req_a, cur, b[nxt] / (dd * lam))
        np.maximum.at(req_b, cur, (a[nxt] + b[nxt] / dd) / lam)
        ratio = max(np.max(req_a / a), np.max(req_b / b))
        if ratio <= 1.0 + 1e-10:
            return True, it, ratio
        a = np.maximum(a, req_a)
        b = np.maximum(b, req_b)
        scale = max(a.max(), b.max())
        a /= scale; b /= scale
        if it % 500 == 499:
            print(f"  iter {it+1} ratio {ratio:.6f}", flush=True)
    return False, iters, ratio


def solve(m, primes):
    lo, hi = 1.0, 1.45
    for _ in range(12):
        mid = (lo + hi) / 2
        ok, it, ratio = feasible(m, primes, mid, iters=3000)
        print(f"m={m} lam={mid:.6f} feasible={ok} iters={it} ratio={ratio:.6f}", flush=True)
        if ok:
            hi = mid
        else:
            lo = mid
    print(f"m={m} primes={primes} lam approx {hi:.6f}")


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else "30"
    if arg == "210":
        solve(210, [2, 3, 5, 7])
    elif arg == "60":
        solve(60, [2, 3, 5])
    else:
        solve(30, [2, 3, 5])
