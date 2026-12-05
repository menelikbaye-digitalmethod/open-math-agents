import Mathlib

namespace OMA.S_mo_234932

/-- A bounded invertible operator gives two-sided norm bounds for every
finite linear combination of its image vectors. Applied to the standard
ℓ² basis this proves the Hilbert-space Riesz bounds mentioned in the
question. It does not establish the stronger basic-sequence property in
the rapidly decreasing sequence topology.

Source: https://mathoverflow.net/questions/234932
Formalization: Operator-norm estimates for finite linear combinations. -/
theorem main : ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (S : Finset ι) (c : ι → ℝ) (v : ι → E),
    ‖∑ i ∈ S, c i • v i‖ ≤ ‖(T.symm : E →L[ℝ] E)‖ * ‖∑ i ∈ S, c i • T (v i)‖ ∧
    ‖∑ i ∈ S, c i • T (v i)‖ ≤ ‖(T : E →L[ℝ] E)‖ * ‖∑ i ∈ S, c i • v i‖ := by
  sorry

end OMA.S_mo_234932