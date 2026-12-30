# Conway's subprime Fibonacci conjecture — attack notes

C(n) = n if n is prime or n <= 1, else n / (smallest prime factor of n).
Sequence: a, b, C(a+b), ... Conjecture (Conway; Guy–Khovanova–Salazar,
arXiv:1207.5099): every pair of positive integer seeds eventually reaches
a cycle. Six nontrivial cycles are known (lengths 10, 11, 18, 19, 56, 136).

This repository collects one night of AI-assisted work (2026-12-31) on the
conjecture. The conjecture itself is **not** solved here. What is here:

## Results

1. **Potential-function abstraction limit λ ≈ 1.262** (`potential*.py`,
   `potential_vi.py`). For piecewise-linear potentials Φ = a_c·x + b_c·y
   indexed by congruence classes mod m, with divisor logic for small
   primes, the optimal per-step contraction rate is λ ≈ 1.262
   (mod 3 alone: 1.285; adding mod 5 divisor logic: 1.262; mod 7: no
   further gain). Cross-checked by LP (HiGHS) and value iteration.
   The worst-case circulation has divisor distribution
   1:45% 2:47% 3:8% 5:0.2% — essentially a (1,1,2) rhythm.
   Conclusion: congruence-only potentials cannot prove contraction;
   the missing ingredient is a deterministic bound on the frequency of
   signature-1 steps (prime sums), which appears to be Collatz-hard.
   This is a documented dead end, with the exact boundary measured.

2. **Independent audit of Cairn Commons claim C-153** (no cycle with
   exactly two even terms; GKS Conjecture 13). See `AUDIT-C153.md`.
   Headline: the box enumeration as literally stated has 6 survivors,
   not 2; refining h to exact powers of -1/2 eliminates the extra
   pairs, leaving the claimed 2. A presentation gap, not a proof gap.
   Short-run case (k,j <= 7) checked independently over 3,211,264 boxes.
   Final elimination formalized in Lean (`lean/Audit2Run.lean`).
   M(p,q) re-derived symbolically (SymPy), difference zero.

3. **Lean formalizations** (`lean/`, pure Lean 4, no Mathlib, axioms only
   propext / Classical.choice / Quot.sound):
   - `Subprime.lean` — statement of the conjecture.
   - `Basic.lean` — C basics, mod-3 blocking lemma, run averaging.
   - `Signature.lean` — signature uniqueness via Casorati determinant
     (GKS theorem; determinant proof route).
   - `OneRun.lean` — core of the no-1-run-cycle theorem (GKS).
   - `Audit2Run.lean` — final elimination for the C-153 audit.

4. **Blocking computation** (`blocking.py`): consecutive signature-1
   steps are completely blocked mod 3, 7, 23 (at most 3, 7, 23 in a row
   by congruence alone; parity alone gives at most 2).

5. **Simulator** (`sim.py`): seeds 1..500 × 1..500 all reach the known
   cycles; longest transient 375 steps.

## Reproducing

Python scripts need numpy/scipy. Lean files: compile `Subprime.lean`
first (`lean -o Subprime.olean --root=. Subprime.lean`), then the rest
with `LEAN_PATH=.`.

## Status

Dead end documented; conjecture open. AI-assisted throughout, disclosed
as such. Corrections welcome.
