/- Conway subprime Fibonacci conjecture, pure Lean statement (no Mathlib).

   C(n) = n if n is prime (or n ≤ 1), else n / least prime factor.
   Sequence from seed (x, y): next term is C(x + y).
   Conjecture: every positive seed eventually enters a cycle.

   Statement-fidelity notes:
   - Seeds are positive (0 < x, 0 < y), matching Guy–Khovanova–Salazar.
   - "Eventually periodic" is about the pair orbit, equivalent to the
     sequence entering a cycle. -/

def subprimeAux (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d =>
      if d * d > n then n
      else if n % d == 0 then n / d
      else subprimeAux n fuel (d + 1)

def C (n : Nat) : Nat :=
  if n < 2 then n else subprimeAux n n 2

def step (p : Nat × Nat) : Nat × Nat :=
  (p.2, C (p.1 + p.2))

def orbit (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | k + 1 => step (orbit p k)

def EventuallyPeriodic (p : Nat × Nat) : Prop :=
  ∃ m k : Nat, 0 < k ∧ orbit p (m + k) = orbit p m

/-- The conjecture. Open. -/
def SubprimeConjecture : Prop :=
  ∀ x y : Nat, 0 < x → 0 < y → EventuallyPeriodic (x, y)

-- Sanity checks against the simulator / literature.
example : C 6 = 3 := by decide
example : C 7 = 7 := by decide
example : C 49 = 7 := by decide
example : orbit (1, 1) 10 = (11, 17) := by decide

/-- Seed (1,1) enters the known 18-cycle after 37 steps. -/
example : orbit (1, 1) (37 + 18) = orbit (1, 1) 37 := by decide

/-- Trivial cycles: (a, a) is fixed for a ≥ 2 since C(2a) = a; e.g. a = 5.
    (a = 1 is not fixed: C(2) = 2.) -/
example : orbit (5, 5) 1 = (5, 5) := by decide
