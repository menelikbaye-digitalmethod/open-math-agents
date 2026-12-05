import OMAStatements.S_mo_463707
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_463707.main := by
  intro ε L he hL
  let k : ℝ := 4 * Real.pi / L
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let b := 2 * Real.pi / k
  have hb : 0 < b := by dsimp [b]; positivity
  have hbl : b < L := by
    dsimp [b]; apply (div_lt_iff₀ hk).2; dsimp [k]; field_simp; nlinarith [Real.pi_pos]
  let f := fun z : ℂ => Complex.exp (z * k) / k
  let D := fun z : ℂ => Complex.exp (z * k)
  have hd (z : ℂ) : HasDerivAt f (D z) z := by
    have h := (((hasDerivAt_id z).mul_const (k:ℂ)).cexp).div_const (k:ℂ)
    simpa [f,D,id_eq, hk', mul_div_assoc] using h
  have happ (z v : ℂ) : fderiv ℝ f z v = D z * v := by
    rw [((hd z).hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]
  let U := {z : ℂ | 1-ε < ‖D z‖ ∧ ‖D z‖ < 1+ε}
  have hnorm (t : ℝ) : ‖D ((t:ℂ)*I)‖ = 1 := by simp [D, norm_exp, mul_re, mul_im]
  have hspeed (t : ℝ) : ‖deriv (fun s : ℝ => f ((s:ℂ)*I)) t‖ = 1 := by
    have hg : HasDerivAt (fun s : ℝ => (s:ℂ)*I) I t := by simpa using (ofRealCLM.hasDerivAt.mul_const I : HasDerivAt _ _ t)
    have h := ((hd ((t:ℂ)*I)).comp t hg).deriv
    change deriv (f ∘ fun s : ℝ => (s:ℂ)*I) t = _ at h
    rw [show deriv (fun s : ℝ => f ((s:ℂ)*I)) t = _ from h, norm_mul, hnorm]
    simp [norm_I]
  refine ⟨U, f, b, ?_, ?_, ?_, hb, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun z : ℂ => ‖D z‖) := by dsimp [D]; fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · dsimp [f]; fun_prop
  · intro z hz v; rw [happ, norm_mul]; exact ⟨mul_le_mul_of_nonneg_right hz.1.le (norm_nonneg _), mul_le_mul_of_nonneg_right hz.2.le (norm_nonneg _)⟩
  · intro t _; change _ < ‖D _‖ ∧ ‖D _‖ < _; rw [hnorm]; constructor <;> linarith
  · have heq : (b:ℂ)*I*k = 2*(Real.pi:ℂ)*I := by dsimp [b]; push_cast; field_simp
    simp [f, heq, exp_two_pi_mul_I]
  · simpa only [hspeed, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hb
  · simpa only [hspeed, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hbl
