import Mathlib

/-!
# OEIS A099742: no term is zero

Source: https://oeis.org/A099742
Credit: @max-otc

Claim: for every n ≥ 1, with p the n-th lesser twin prime (A001359, offset 1), there is a
positive integer B such that (p - B^2)^2 + B is also a lesser twin prime. This is the same as
saying that a(n) ≠ 0 for all n.
Conventions: the 'twin prime' condition is read as 'lesser of a twin prime pair', which matches
the listed data (for example n=1: B=1 gives 5). The subtraction p - B^2 is taken in ℤ.
-/

namespace OMA.S_oeis_a099742

/-- m is the lesser of a twin prime pair. -/
def IsLesserTwin (m : ℕ) : Prop := m.Prime ∧ (m + 2).Prime

/-- A001359(n), offset 1: the n-th lesser twin prime. -/
noncomputable def lesserTwin (n : ℕ) : ℕ := Nat.nth IsLesserTwin (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, 0 < B ∧
    IsLesserTwin ((((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat) := by
  sorry

end OMA.S_oeis_a099742
