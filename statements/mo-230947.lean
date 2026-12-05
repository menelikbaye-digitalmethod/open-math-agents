import Mathlib

/-! # Bott-Samelson theorem for simplicial sets
Source: https://mathoverflow.net/questions/230947 -/

namespace OMA.S_mo_230947

/-- In the constant pointed simplicial set with one non-basepoint, the two
candidate algebra values are the tensor algebra on `ℤ` and the group ring of
`ℤ`. Since a homotopy equivalence between constant simplicial sets is a
bijection, an algebra morphism giving such an equivalence would be a ring
isomorphism. This rules out the proposed equivalence in either direction. -/
theorem main : ¬ Nonempty (TensorAlgebra ℤ ℤ ≃+* AddMonoidAlgebra ℤ ℤ) := by
  sorry

end OMA.S_mo_230947
