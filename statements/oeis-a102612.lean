import Mathlib

/-!
# OEIS A102612: Infinitely many intervals with a uniquely attained prime count

https://oeis.org/A102612 conjectures that the sequence has infinitely many
terms. Each positive parameter `a) contributes a term when a positive prime
count in the open intervals `(a*n, (a+1)*n)` occurs for exactly one positive
integer `n`.
-/

namespace OMA.S_oeis_a102612

def intervalPrimeCount (a n : ℕ) : ℕ :=
  ((Finset.Ioo (a * n) ((a + 1) * n)).filter Nat.Prime).card

def contributes (a : ℕ) : Prop :=
  0 < a ∧ ∃ c : ℕ, 0 < c ∧
    ∃! n : ℕ, 0 < n ∧ intervalPrimeCount a n = c

theorem main : Set.Infinite {a : ℕ | contributes a} := by
  sorry

end OMA.S_oeis_a102612
