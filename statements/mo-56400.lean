import Mathlib

namespace OMA.S_mo_56400

/-- The proposed diameter-independent estimate with the full H¹ norm fails
on intervals of arbitrarily large length, even for the one-dimensional
space of constant functions. For u=1 on (0,L), both the L² and H¹ norms
are √L, so the claimed estimate would require √L ≤ (C/L)√L.
This statement gives an explicit counterexample for every C≥0; estimates
with additional scale restrictions or homogeneous Sobolev seminorms are
not addressed.

Source: https://mathoverflow.net/questions/56400
Formalization: The norm comparison for the constant function is reduced
to its elementary exact value on an interval. -/
theorem main : ∀ C : ℝ, 0 ≤ C → ∃ L : ℝ, 0 < L ∧
    (∫ x in (0:ℝ)..L, (1:ℝ)) = L ∧
    Real.sqrt L > (C / L) * Real.sqrt L := by
  sorry

end OMA.S_mo_56400