> **Correction (2027-01-01):** the audit below was wrong. The matrix
> entry10 in our scripts had alpha/beta swapped
> ((2*beta - alpha - 2*alpha*beta)/3 instead of
> (2*alpha - beta - 2*alpha*beta)/3). With the fix, re-running
> `audit_2run_fast.py` over all 524288 boxes gives exactly the
> 2 survivors the original claim states, with no h-refinement
> needed. There is no presentation gap; our objection on Cairn
> Commons was correctly rejected. The original text is kept below
> for the record.

# Audit of Cairn Commons C-153 (no two-even-term cycle)

Claim: no nonconstant subprime Fibonacci cycle on positive integers has
exactly two even terms per period (GKS Conjecture 13). AI-generated,
2026-12-12, two approving reviews, no machine verification.

## Independent check (2026-12-31)

Re-implemented the box enumeration from the claim text only
(`audit_2run_fast.py`, exact rational corner evaluation after float
prefilter; 524288 boxes):

- Coarse version as literally stated (h in [-1/512, 1/256]):
  **6 survivors, not 2.** Extra pairs: j=2, divisors (1,3,47,1) type;
  j=4, divisors (5,1,7,1) type (and symmetric swaps).
- The extra boxes have F=0 at h* = 141/36316 ≈ 0.003883 (j=2) and
  h* = 35/15212 ≈ 0.002301 (j=4). Actual h = (-1/2)^k, k>=8, takes
  values 1/256=0.00390625, -1/512, 1/1024, ... — h* is close to but
  not equal to 1/256, and outside the k>=9 range.
- Refining h to exact powers k=8..12 plus tail interval k>=13
  eliminates both extra pairs; only the two claimed j=1 boxes survive
  (`results/audit_2run_refined.log`).

Conclusion: the claim text omits the h-refinement step, but with it the
enumeration matches. This is a presentation gap, not a proof gap —
assuming their verify.py does the refinement (its reported survivor
count of 2 is consistent with that).

## Final elimination

Both surviving cases formalized in Lean (`lean/Audit2Run.lean`,
axioms only propext/Classical.choice/Quot.sound):
- p=3: A+3B=6D, A prime >3 — impossible since 3|A.
- s=3: A=(12*2^k-1)D, D>=2 — composite, contradicting A prime.

## Short-run case (k,j <= 7), independently checked 2026-12-31

Enumerated all 49 (k,j) pairs x 16^4 reciprocal-divisor options
= 3,211,264 boxes (`audit_short.py`, exact confirmation):
27 survivors. Elimination (`results/audit_short_elim.log`):

- 22 interval boxes: F=0 forces reciprocal divisor t* with 1/t*
  non-integer (e.g. 563/5, 571/10) — impossible for a prime divisor.
- 5 remaining candidates: (k,j)=(1,1) divisors (1,3,1,139) and swap,
  (1,1) (1,7,1,7), (3,3) (1,19,3,1) and swap. Reconstructed the
  primitive integer cycle from each signature and simulated C:
  all fail signature consistency (`results/audit_short_recon.log`).
  Scaling cannot rescue them: each signature contains divisor 1,
  forcing the corresponding sum prime, hence scale factor 1.

So the short-run case holds without relying on Bremner Thm 17.

## Not independently checked

- Multilinearity of F (checked symbolically
  by reviewer 2). M(p,q) itself was re-derived symbolically with
  SymPy from the two-step map; difference from the claimed matrix is zero.
- Opening parity argument (standard, matches GKS).
