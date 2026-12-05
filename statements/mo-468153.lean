import Mathlib
/-! # Is anything known about the center of the Fomin-Kirillov algebra?
https://mathoverflow.net/questions/468153

We test the conjecture in the known finite-dimensional case m=3, using the cyclic presentation and its degree-four top component. -/
namespace OMA.S_mo_468153
abbrev F := FreeAlgebra ℚ (Fin 3)
def x : Fin 3 → F := FreeAlgebra.ι ℚ
inductive Rel : F → F → Prop
| sq (i) : Rel (x i * x i) 0
| pos : Rel (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) 0
| neg : Rel (x 1 * x 0 + x 2 * x 1 + x 0 * x 2) 0
abbrev A := RingQuot Rel
noncomputable def g (i : Fin 3) : A := RingQuot.mkAlgHom ℚ Rel (x i)
noncomputable def top : Submodule ℚ A := Submodule.span ℚ (Set.range (fun w : Fin 4 → Fin 3 => g (w 0) * g (w 1) * g (w 2) * g (w 3)))
theorem main : ∀ z : A, (∀ y, z * y = y * z) → ∃ q : ℚ, z - algebraMap ℚ A q ∈ top := by sorry
end OMA.S_mo_468153
