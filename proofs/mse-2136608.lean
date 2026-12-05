import OMAStatements.S_mse_2136608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2136608.main := by
  intro k _ n f
  let R := MvPolynomial (Fin (n + 1)) k
  let K := FractionRing R
  let p := (MvPolynomial.finSuccEquiv k (n + 1) f).map (algebraMap R K)
  let L := p.SplittingField
  change FiniteDimensional K L ∧ p.IsSplittingField K L ∧ (p.Separable → IsGalois K L ∧ ∃ e : IntermediateField K L ≃o (Subgroup (L ≃ₐ[K] L))ᵒᵈ, ∀ M, (e M).ofDual = M.fixingSubgroup)
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro hsep
  letI : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  exact ⟨inferInstance, ⟨IsGalois.intermediateFieldEquivSubgroup, fun _ => rfl⟩⟩