import Mathlib

/-!
# OEIS A257315: EKG-like sequence on numbers of the form prime + 32

Source: https://oeis.org/A257315
Credit: @max-otc

Claim: a(1) = 34, a(2) = 35, and for n > 2, a(n) is the smallest number of the form prime + 32
not already used that shares a factor with a(n-1). Conjecture: n ↦ a(n) - 32 is a permutation
of the primes, i.e. a bijection from {n ≥ 1} onto the set of primes.
Conventions: offset 1; 'shares a factor' means gcd > 1; the next term is defined by sInf.
The history is stored as a list with the newest term first.
-/

namespace OMA.S_oeis_a257315

/-- Next term given the history (newest first): the least prime + 32 not in the history
with gcd > 1 against the newest term. -/
noncomputable def step (l : List ℕ) : ℕ :=
  sInf {m : ℕ | (∃ p, p.Prime ∧ m = p + 32) ∧ m ∉ l ∧ 1 < Nat.gcd m l.headI}

/-- History of the sequence after `n+1` terms, newest first. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [34]
  | 1 => [35, 34]
  | (n + 2) => step (L (n + 1)) :: L (n + 1)

/-- The sequence A257315 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (L (n - 1)).headI

theorem main : Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257315
