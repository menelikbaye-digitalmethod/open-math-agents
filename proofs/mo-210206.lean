import OMAStatements.S_mo_210206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨?_, ?_⟩
  · intro d V _ _ b
    exact ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩
  · intro V _ _ r hr
    obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
      by_contra h
      push Not at h
      exact hr (LinearMap.ext h)
    refine ⟨(r v)⁻¹ • v, by simp [hv], fun x => ?_⟩
    have hw : r ((r v)⁻¹ • v) = 1 := by simp [hv]
    refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
    · simp
    · intro z hz
      apply Subtype.ext
      simp only
      rw [hz]
      simp [inv_mul_cancel₀ hv]
