import OMAStatements.S_mo_215830
import Mathlib
open NumberField OMA.S_mo_215830
theorem OMA.solution : type_of% @OMA.S_mo_215830.main := by
  intro E K F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgen
  let r : (L ≃ₐ[K] L) →* (F ≃ₐ[E] F) := (AlgEquiv.restrictNormalHom (F := E) (K₁ := L) F).comp (AlgEquiv.restrictScalarsHom E)
  have hc (s : L ≃ₐ[K] L) (x : F) : algebraMap F L (r s x) = s (algebraMap F L x) := by
    exact AlgEquiv.restrictNormal_commutes _ _ _
  refine ⟨r, ?_, hc, ?_⟩
  · intro a b hab
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range (algebraMap F L)) := by rw [hgen]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨z,rfl⟩ := hx; rw [← hc, ← hc, hab]
    | algebraMap => simp
    | add => simp_all
    | mul => simp_all
    | inv => simp_all
  · intro P _ s hs x
    let z : 𝓞 F := ⟨r s (x : F) - x, ((x.property.map ((r s).restrictScalars ℤ)).sub x.property)⟩
    refine ⟨z, ?_, rfl⟩
    obtain ⟨w, hw, he⟩ := hs (algebraMap (𝓞 F) (𝓞 L) x)
    change algebraMap (𝓞 F) (𝓞 L) z ∈ P
    suffices hh : algebraMap (𝓞 F) (𝓞 L) z = w by rwa [hh]
    apply Subtype.ext
    change algebraMap F L (r s (x : F) - x) = (w : L)
    rw [map_sub, hc, he]
    rfl
