import OMAStatements.S_mo_356161
import Mathlib

open MeasureTheory
open OMA.S_mo_356161 (coeff)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356161.main) := by
  intro h
  obtain ⟨K, hK, hbound⟩ := h 2 4 2 (1/4) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let w : ℝ → ℝ := fun θ => |θ| ^ ((2 : ℝ) * (1/4))
  let A : ℝ := ∫ θ in (-Real.pi)..Real.pi, w θ
  let c : ℝ := |K * A| + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let F : ℝ → ℂ := fun θ => (c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have per : Function.Periodic F (2 * Real.pi) := by
    intro x
    dsimp [F]
    push_cast
    rw [add_mul, Complex.exp_periodic]
  have con : Continuous F := by
    dsimp [F]
    fun_prop
  have intF : IntervalIntegrable F volume (-Real.pi) Real.pi :=
    con.intervalIntegrable (-Real.pi) Real.pi
  have hn (θ : ℝ) : ‖F θ‖ = c := by
    simp [F, Complex.norm_exp_ofReal_mul_I, abs_of_pos hc]
  have cw : Continuous w := by
    dsimp [w]
    exact continuous_abs.rpow_const (fun θ => Or.inr (by norm_num))
  have wint : (fun θ => ‖F θ‖ ^ (2 : ℝ) * |θ| ^ ((2 : ℝ) * (1/4))) = fun θ => c ^ 2 * w θ := by
    funext θ
    simp only [hn, Real.rpow_two, w]
  have intW : IntervalIntegrable (fun θ => ‖F θ‖ ^ (2 : ℝ) * |θ| ^ ((2 : ℝ) * (1/4))) volume (-Real.pi) Real.pi := by
    rw [wint]
    exact (continuous_const.mul cw).intervalIntegrable _ _
  have hf : coeff F 1 = (c : ℂ) := by
    unfold coeff
    have he (θ : ℝ) : F θ * Complex.exp (-(((1 : ℕ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I) = (c : ℂ) := by
      dsimp [F]
      rw [mul_assoc, ← Complex.exp_add]
      simp
    simp_rw [he]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    exact (mul_div_cancel_left₀ _ hπ)
  have hh := (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (‖coeff F (n + 1)‖ ^ (4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) * 0))) 0).trans (hbound F per intF intW)
  simp only [zero_add, hf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Nat.cast_one, Real.one_rpow, mul_one] at hh
  rw [Real.rpow_ofNat c 4, wint, intervalIntegral.integral_const_mul] at hh
  change ENNReal.ofReal (c ^ 4) ≤ ENNReal.ofReal (K * (c ^ 2 * A)) at hh
  have hlt : K * A < c ^ 2 := by
    dsimp [c]
    nlinarith [le_abs_self (K * A), abs_nonneg (K * A), sq_nonneg |K * A|]
  have ht := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hc)
  have hbad : K * (c ^ 2 * A) < c ^ 4 := by nlinarith only [ht]
  have hp : 0 < c ^ 4 := by positivity
  have H : ENNReal.ofReal (K * (c ^ 2 * A)) < ENNReal.ofReal (c ^ 4) := by
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hbad
  exact (not_lt_of_ge hh) H
