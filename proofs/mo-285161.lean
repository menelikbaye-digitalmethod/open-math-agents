import OMAStatements.S_mo_285161
import Mathlib
open OMA.S_mo_285161
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_285161.main := by
  let f : ℂ ≃ ℂ := Equiv.addRight 1
  refine ⟨f, ?_, isometry_add_right 1, ?_⟩
  · change Differentiable ℂ (fun x : ℂ => x + 1)
    fun_prop
  · rintro ⟨F,hF,h⟩
    let a : M := ⟨(-1,1), by norm_num⟩
    let b : M := ⟨(-1,-1), by norm_num⟩
    let c : M := ⟨(-1,0), by norm_num⟩
    obtain ⟨ha,ha'⟩ := h a (by norm_num [moment,a])
    obtain ⟨hb,hb'⟩ := h b (by norm_num [moment,b])
    have A : (F a).val.1 = 0 := by simpa [f,a] using ha'
    have B : (F b).val.1 = 0 := by simpa [f,b] using hb'
    have D := hF a b
    have E := hF c a
    have G := hF c b
    simp only [OMA.S_mo_285161.sq,A,B] at D E G
    norm_num [a,b,c, Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at D E G
    simp [moment,Complex.normSq_apply] at ha hb
    have S : ((F a).val.2.re + (F b).val.2.re)^2 + ((F a).val.2.im + (F b).val.2.im)^2 = 0 := by linear_combination 2*ha+2*hb-D
    obtain ⟨r,i⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp S
    have zeroSq : ∀ {x : ℝ}, x^2 = 0 → x = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    have R := eq_neg_of_add_eq_zero_left (zeroSq r)
    have I := eq_neg_of_add_eq_zero_left (zeroSq i)
    rw [R,I] at E
    apply (F c).property
    apply Prod.ext <;> apply Complex.ext <;> change _ = (0:ℝ) <;> apply zeroSq <;> nlinarith only [E,G,hb,sq_nonneg (F c).val.1.re,sq_nonneg (F c).val.1.im,sq_nonneg (F c).val.2.re,sq_nonneg (F c).val.2.im]
