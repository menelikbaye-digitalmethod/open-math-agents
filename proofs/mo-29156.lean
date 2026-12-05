import OMAStatements.S_mo_29156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_29156.main := by
  intro R K E _ _ _ _ _ _ _ _ _ _ σ lam hfix
  rintro ⟨v, hv, hev⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors R) v (Algebra.IsIntegral.isIntegral (R := K) v)
  let a := algebraMap R K (m : R)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp m.property)
  let w := a • v
  have hw : w ≠ 0 := smul_ne_zero ha hv
  have hi : IsIntegral R w := by
    dsimp [w, a]
    rw [IsScalarTower.algebraMap_smul K (m : R) v]
    exact hm
  have he : σ w = lam • w := by simp [w, map_smul, hev, smul_comm a lam]
  have hl : lam ≠ 0 := by
    intro h
    simpa [h, hw] using he
  have hl' : algebraMap K E lam ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hl
  let C : Set E := {x : E | IsIntegral R x ∧ σ x = lam • x}
  have heq : Submodule.span K C = Submodule.span K {w} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have hex : σ x = lam • x := hx.2
      have hf : σ (x / w) = x / w := by
        rw [map_div₀, hex, he, Algebra.smul_def, Algebra.smul_def]
        field_simp [hl', hw] <;> ring
      obtain ⟨c,hc⟩ := hfix _ hf
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hw]⟩
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr ⟨hi, he⟩
  change Module.finrank K (Submodule.span K C) = 1
  rw [heq, finrank_span_singleton hw]
