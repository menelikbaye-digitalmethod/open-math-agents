import Mathlib

/-!
# OEIS A365642: a(1)=1, a(2)=2; a(n) = smallest unused k with rad(k) | a(n-2)+a(n-1)

Source: https://oeis.org/A365642
Credit: @max-otc

Claim: the sequence is a permutation of the natural numbers (positive integers).
Conventions: offset 1; rad(k) | m is expressed as k.primeFactors ⊆ m.primeFactors (k > 0, m > 0).
The sequence is built by a list of terms (most recent first); a n is the n-th term.
Stated as: a is a bijection from {n ≥ 1} onto {m ≥ 1}.
-/

namespace OMA.S_oeis_a365642

/-- One step: prepend the smallest unused positive k with rad k dividing the sum of the last two terms. -/
noncomputable def step (l : List ℕ) : List ℕ :=
  match l with
  | x :: y :: _ => (sInf {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (x + y).primeFactors ∧ k ∉ l}) :: l
  | _ => l

/-- Reverse-ordered list of the first n+2 terms. -/
noncomputable def lst : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => step (lst n)

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (lst n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a365642
