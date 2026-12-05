import Mathlib

/-!
# Hopf algebras without coderivation

Source: https://mathoverflow.net/questions/321713

The question asks for an example of a complex Hopf algebra `H`, different from `ℂ`, that admits
no nonzero coderivation, and whether such Hopf algebras can be classified.

The first part is stated here: there is a complex Hopf algebra `H` that is not `ℂ` (the
structure map `ℂ → H` is not surjective) on which every coderivation is zero. A coderivation is
a linear map `d : H → H` with `Δ ∘ d = (d ⊗ id + id ⊗ d) ∘ Δ`. The classification part is not
stated.
-/

namespace OMA.S_mo_321713

/-- `d` is a coderivation of the coalgebra underlying `H`. -/
def IsCoderivation {H : Type} [Ring H] [HopfAlgebra ℂ H] (d : H →ₗ[ℂ] H) : Prop :=
  Coalgebra.comul ∘ₗ d =
    (TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d) ∘ₗ Coalgebra.comul

theorem main :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H),
      ¬ Function.Surjective (algebraMap ℂ H) ∧ ∀ d : H →ₗ[ℂ] H, IsCoderivation d → d = 0 := by
  sorry

end OMA.S_mo_321713
