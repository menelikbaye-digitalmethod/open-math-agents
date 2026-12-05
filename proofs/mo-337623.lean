import OMAStatements.S_mo_337623
import Mathlib

open OMA.S_mo_337623

theorem OMA.solution : type_of% @OMA.S_mo_337623.main := by
  intro N hN k f u hf hu
  rcases hf with ⟨hol, trans, cusp⟩
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have pos (z : ℂ) (hz : 0 < z.im) : 0 < ((N : ℂ)*z).im := by
    simp [Complex.mul_im]; positivity
  refine ⟨fun z => (f ((N : ℂ)*z)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hg : Differentiable ℂ (fun z : ℂ => (N:ℂ)*z) := by fun_prop
    exact hol.comp hg.differentiableOn (fun z hz => pos z hz)
  · intro a b c d det hg z hz
    rcases hg with ⟨ha, hc, hd⟩
    rcases hc with ⟨t, ht⟩
    push_cast at ht ha hd
    let C : ℤ := (N:ℤ)*t
    have eqc : c = C * N := by dsimp [C]; rw [ht]; ring
    have cg : ((C:ℂ)*((N:ℂ)*z)+d) = (c:ℂ)*z+d := by rw [eqc]; push_cast; ring
    have hh := trans a ((N:ℤ)*b) C d (by rw [eqc] at det; nlinarith only [det]) (by
      refine ⟨dvd_trans ?_ ha, dvd_mul_right _ _, dvd_mul_right _ _, dvd_trans ?_ hd⟩ <;> exact dvd_pow_self _ (by decide : 2 ≠ 0)) ((N:ℂ)*z) (pos z hz)
    rw [cg] at hh
    push_cast at hh
    simpa only [mul_div_assoc, ← mul_add, mul_left_comm (a:ℂ) (N:ℂ)] using hh
  · intro a b c d det
    obtain ⟨Y,M,h⟩ := cusp ((N:ℚ)*a) ((N:ℚ)*b) c d (by nlinarith [mul_pos (show 0 < (N:ℚ) by exact_mod_cast hN) det])
    refine ⟨Y,M,?_⟩
    intro z hz hpos
    have hh := h z hz hpos
    push_cast at hh
    simpa only [mul_assoc, ← mul_add, mul_div_assoc] using hh
  · intro z hz
    have hh := hu ((N:ℂ)*z) (pos z hz)
    have e : 2 * Real.pi * Complex.I * z / (1:ℕ) = 2 * Real.pi * Complex.I * ((N:ℂ)*z) / (N:ℂ) := by push_cast; field_simp
    simpa only [e] using hh
  · intro z hz
    change f z = f ((N:ℂ)*(z/N))
    congr 1
    field_simp
