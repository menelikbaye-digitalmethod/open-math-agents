import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _ F D
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective hinj I g
    exact ⟨h, fun x => hh x.1 x.2⟩
  · intro hF r hr m
    let e := LinearEquiv.toSpanNonzeroSingleton R R r hr
    obtain ⟨h, hh⟩ := hF (Ideal.span {r}) ⟨{r}, by simp⟩
      ((LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap)
    refine ⟨h 1, ?_⟩
    have h1 := hh (e 1)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1
    have h2 : ((e 1 : Ideal.span {r}) : R) = r := by
      simp [e]
    rw [h2] at h1
    simpa [← map_smul] using h1
  · intro hP hD
    apply Module.Baer.injective
    intro I g
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I)
    by_cases ha0 : a = 0
    · refine ⟨0, fun x hx => ?_⟩
      have : x = 0 := by
        rw [ha, ha0] at hx
        simpa using hx
      subst this
      simp only [LinearMap.zero_apply]
      have : (⟨0, hx⟩ : I) = 0 := rfl
      rw [this, map_zero]
    · have haI : a ∈ I := by rw [ha]; exact Ideal.mem_span_singleton_self a
      obtain ⟨y, hy⟩ := hD a ha0 (g ⟨a, haI⟩)
      refine ⟨LinearMap.toSpanSingleton R M y, fun x hx => ?_⟩
      have hx' := hx
      rw [ha] at hx'
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton (R := R)).mp hx'
      have : (⟨c • a, hx⟩ : I) = c • ⟨a, haI⟩ := rfl
      rw [this, map_smul]
      simp only [LinearMap.toSpanSingleton_apply]
      simp only at hy
      rw [hy, map_smul]

