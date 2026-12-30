#!/usr/bin/env python3
"""Stage 1: prime-growth blocking tables.

Consecutive prime steps: terms follow Fibonacci-like sums. Mod p, a prime
step requires the sum residue != 0 (else divisible by p). State (a,b) mod p,
transition (b, a+b) allowed iff a+b != 0 mod p.
Question: which states can sustain prime growth forever (lie on/reach a
cycle), and how long can transient prime runs last?
"""
from collections import defaultdict


def analyze(moduli):
    # state: tuple of (a,b) per modulus; but CRT: single modulus M with
    # constraint sum not 0 mod p for each p | M is equivalent.
    M = 1
    for p in moduli:
        M *= p
    states = [(a, b) for a in range(M) for b in range(M)]
    nxt = {}
    for a, b in states:
        s = (a + b) % M
        if all(s % p != 0 for p in moduli):
            nxt[(a, b)] = (b, s)
    # find states that can run forever: iteratively prune states with no successor
    alive = set(nxt)
    changed = True
    while changed:
        changed = False
        for st in list(alive):
            if nxt[st] not in alive:
                alive.discard(st)
                changed = True
    # max transient length to death
    memo = {}

    def run_len(st, seen):
        if st not in nxt:
            return 0
        if st in alive:
            return float("inf")
        if st in memo:
            return memo[st]
        memo[st] = 1 + run_len(nxt[st], seen)
        return memo[st]

    finite = [run_len(st, set()) for st in states if st not in alive]
    print(f"moduli={moduli} M={M} states={len(states)} "
          f"forever-states={len(alive)} ({len(alive)/len(states):.1%}) "
          f"max finite prime-run={max(finite) if finite else 0}")
    return alive


if __name__ == "__main__":
    for moduli in ([3], [5], [7], [11], [13], [3, 5], [3, 7], [3, 5, 7],
                   [3, 5, 7, 11], [3, 5, 7, 11, 13]):
        analyze(moduli)
