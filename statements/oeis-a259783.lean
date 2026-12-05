import Mathlib

/-!
# OEIS A259783: minimal recurrence order for bounded derangements of bandwidth 10

Václav Kotěšovec proposed this order on July 7, 2015.
Source: https://oeis.org/A259783
Credit: @minho1511

We use the interpretation of recurrence order in the merged statements for
A259780–A259782: rational, homogeneous, constant coefficients, with an
arbitrary starting index allowed when testing minimality.
-/

namespace OMA.S_oeis_a259783

/-- Count the permutations of n positions moving every element between one and ten places. -/
noncomputable def sequence (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ∀ i : Fin n, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ 10).card

/-- A monic recurrence of the specified order, starting at index N. -/
def HasRecurrence (order N : ℕ) : Prop :=
  ∃ c : Fin order → ℚ, ∀ n : ℕ, N ≤ n →
    (sequence (n + order) : ℚ) = ∑ j : Fin order, c j * sequence (n + j.val)

theorem main : HasRecurrence 92890 0 ∧
    ∀ order N : ℕ, HasRecurrence order N → 92890 ≤ order := by
  sorry

end OMA.S_oeis_a259783
