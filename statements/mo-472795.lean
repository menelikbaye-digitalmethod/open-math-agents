import Mathlib

/-!
# Enriched tensor product of chain complexes

Source: https://mathoverflow.net/questions/472795

We test the proposed induced (total) tensor product on full tensor-closed
subcategories of real vector spaces, enriched in real vector spaces by their
ordinary spaces of linear maps. Closure under the tensor unit and binary tensor
is enough to restrict the ambient monoidal constraints in a replete full
subcategory. We state the object-level requirement of the proposed product:
on nonnegatively graded complexes its term in degree `n` must be the finite
biproduct of the indicated tensor products. Failure even at this level
rules out the induced monoidal structure, independently of enrichment on
complexes.
-/
namespace OMA.S_mo_472795

abbrev Vec := ModuleCat.{0} ℝ
abbrev Cx (P : Vec → Prop) := {A : ChainComplex Vec ℕ // ∀ n, P (A.X n)}

theorem main : ∀ P : Vec → Prop,
    (∀ V W : Vec, P V → Nonempty (V ≃ₗ[ℝ] W) → P W) →
    P (ModuleCat.of ℝ ℝ) →
    (∀ V W : Vec, P V → P W → P (ModuleCat.of ℝ (TensorProduct ℝ V W))) →
    ∃ T : Cx P → Cx P → Cx P, ∀ A B n,
      Nonempty (((T A B).1.X n) ≃ₗ[ℝ]
        ((i : Fin (n+1)) → TensorProduct ℝ (A.1.X i.val) (B.1.X (n-i.val)))) := by
  sorry

end OMA.S_mo_472795
