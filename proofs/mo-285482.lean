import OMAStatements.S_mo_285482
import Mathlib
open OMA.S_mo_285482
theorem OMA.solution : type_of% @OMA.S_mo_285482.main := by
  constructor
  · exact ⟨![1,0,0], ![0,1,0], by norm_num [minor]⟩
  intro a b h
  unfold minor at h
  let d := a 0*b 1-a 1*b 0
  have hd : d ≠ 0 := h
  refine ⟨(a 1*b 2-a 2*b 1)/d, (a 2*b 0-a 0*b 2)/d, ?_⟩
  intro x hx
  constructor
  · rintro ⟨u, hu⟩
    have hz : form a x = 0 ∧ form b x = 0 := by rcases hu with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> simp_all
    obtain ⟨ha,hb⟩ := hz
    unfold form at ha hb
    have e : x = x 2 • ![(a 1*b 2-a 2*b 1)/d,(a 2*b 0-a 0*b 2)/d,1] := by
      funext i
      fin_cases i
      · change x 0 = x 2 * ((a 1*b 2-a 2*b 1)/d)
        rw [← mul_div_assoc, eq_div_iff hd]
        dsimp [d]
        linear_combination b 1*ha - a 1*hb
      · change x 1 = x 2 * ((a 2*b 0-a 0*b 2)/d)
        rw [← mul_div_assoc, eq_div_iff hd]
        dsimp [d]
        linear_combination a 0*hb - b 0*ha
      · simp [Pi.smul_apply, smul_eq_mul]
    exact ⟨x 2, fun hh => hx (by simpa [hh] using e), e⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨0, Or.inl ⟨?_,?_⟩⟩ <;>
      simp [form, Pi.smul_apply, smul_eq_mul] <;> field_simp [hd] <;> dsimp [d] <;> ring
