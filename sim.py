#!/usr/bin/env python3
"""Conway subprime Fibonacci simulator + seed scan.

C(n): n if n prime (or n<=1), else n / least prime factor.
Sequence: a, b, C(a+b), ...
Conjecture: every positive seed eventually enters a cycle.
Known nontrivial cycles (Guy-Khovanova-Salazar): lengths 10, 11, 18, 19, 56, 136,
plus trivial cycles a,a,a,...
"""
import sys
from collections import Counter


def least_prime_factor(n):
    if n < 2:
        return None
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1 if d == 2 else 2
    return None  # prime


def C(n):
    p = least_prime_factor(n)
    return n if p is None else n // p


def orbit(a, b, max_steps=100000):
    seen = {}
    seq = [a, b]
    x, y = a, b
    for step in range(max_steps):
        if (x, y) in seen:
            start = seen[(x, y)]
            return seq, start, step - start  # transient pairs, cycle length
        seen[(x, y)] = step
        z = C(x + y)
        seq.append(z)
        x, y = y, z
    return seq, None, None


def scan(limit):
    cycles = Counter()
    worst = (0, None)
    max_term = (0, None)
    for a in range(1, limit + 1):
        for b in range(1, limit + 1):
            seq, start, clen = orbit(a, b)
            if clen is None:
                print("NO CYCLE FOUND", a, b)
                continue
            cycles[clen] += 1
            if start > worst[0]:
                worst = (start, (a, b))
            m = max(seq)
            if m > max_term[0]:
                max_term = (m, (a, b))
    print(f"seeds 1..{limit} x 1..{limit}")
    print("cycle lengths:", sorted(cycles.items()))
    print("longest transient:", worst)
    print("largest term:", max_term)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        a, b = int(sys.argv[1]), int(sys.argv[2])
        seq, start, clen = orbit(a, b)
        print(seq)
        print("transient", start, "cycle length", clen)
    else:
        scan(int(sys.argv[1]) if len(sys.argv) > 1 else 200)
