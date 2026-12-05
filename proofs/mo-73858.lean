import OMAStatements.S_mo_73858
import Mathlib
open OMA.S_mo_73858

private noncomputable def gauss : Family := fun t n => (Real.exp (-(Real.pi * (n : ℝ)^2) * t) : ℂ)

private theorem gaussTheta : Theta 1 gauss := by
  intro t ht n
  unfold gauss
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem gaussHoriz : Horizontal 1 gauss := by
  intro t ht n
  have h := (Real.hasDerivAt_exp (-(Real.pi * (n : ℝ)^2) * t)).comp t
    ((hasDerivAt_id t).const_mul (-(Real.pi * (n : ℝ)^2)))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa only [gauss, Nat.cast_one, div_one, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_one, mul_comm] using hc

private theorem summ (t : ℝ) (ht : 0 < t) : Summable (fun n : ℤ => Real.exp (- (2 * Real.pi * t) * (n : ℝ)^2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hg : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(2 * Real.pi * t)))) :=
    Real.summable_exp_nat_mul_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hh : Summable (fun n : ℕ => Real.exp (-(2 * Real.pi * t) * (n : ℝ)^2)) := by
    refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => Real.exp_le_exp.mpr ?_)
    have hn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast (Nat.le_pow (a := n) (b := 2) (by decide))
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi * t by positivity) (sub_nonneg.mpr hn)]
  constructor <;> simpa using hh

private theorem value (t : ℝ) : multiply gauss gauss t 0 = (↑(∑' n : ℤ, Real.exp (-(2 * Real.pi * t) * (n : ℝ)^2)) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [gauss, zero_sub, Int.cast_neg, neg_sq, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73858.main) := by
  intro h
  have hf := h 1 1 (by decide) (by decide) gauss gauss gaussTheta gaussHoriz gaussTheta gaussHoriz
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => multiply gauss gauss s 0) 0 t := by
    intro t ht
    simpa only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, neg_zero, Complex.ofReal_zero, zero_mul] using hf t ht 0
  have he : multiply gauss gauss 1 0 = multiply gauss gauss 2 0 := by
    apply (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) (by norm_num) (by norm_num)
    rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffOn t ht)]
    simp
  have her := congrArg Complex.re he
  rw [value, value, Complex.ofReal_re, Complex.ofReal_re] at her
  have hlt := Summable.tsum_lt_tsum (i := (1 : ℤ))
    (show (fun n : ℤ => Real.exp (-(2 * Real.pi * 2) * (n : ℝ)^2)) ≤
          (fun n : ℤ => Real.exp (-(2 * Real.pi * 1) * (n : ℝ)^2)) from
      fun n => Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (n : ℝ))]))
    (Real.exp_lt_exp.mpr (by push_cast; nlinarith [Real.pi_pos]))
    (summ 2 (by norm_num)) (summ 1 (by norm_num))
  exact hlt.ne her.symm
