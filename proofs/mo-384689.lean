import OMAStatements.S_mo_384689
import Mathlib

open MeasureTheory
noncomputable section
private def distIn (b : Bool) (x : ℝ) : ℝ := if b then x else 1 - x
private def sol (k : ℝ) (b : Bool) (x : ℝ) := Real.exp (k * distIn b x)

private theorem smoothSol (k : ℝ) (b : Bool) : ContDiff ℝ ⊤ (sol k b) := by
  cases b <;> unfold sol distIn <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private theorem derivSol (k : ℝ) (b : Bool) (x : ℝ) :
    (if b then (1 : ℝ) else -1) * deriv (sol k b) x = k * sol k b x := by
  cases b
  · have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul k).exp.deriv
    change deriv (fun x : ℝ => Real.exp (k * (1-x))) x = Real.exp (k * (1-x)) * (k * (0-1)) at h
    change -1 * deriv (fun x : ℝ => Real.exp (k * (1-x))) x = k * Real.exp (k * (1-x))
    rw [h]
    ring
  · have h := ((hasDerivAt_id x).const_mul k).exp.deriv
    change deriv (fun x : ℝ => Real.exp (k * x)) x = Real.exp (k*x) * (k*1) at h
    change 1 * deriv (fun x : ℝ => Real.exp (k*x)) x = k * Real.exp (k*x)
    rw [h]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_384689.main := by
  refine ⟨2, 1, fun t => (t + 1)^2 / 4, fun ε => sol (1 / ε - 2 * ε),
    fun ε => sol (1 / ε), by norm_num, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro t
    positivity
  · intro ε he b
    refine ⟨smoothSol _ _, smoothSol _ _, ?_, ?_, ?_⟩
    · cases b <;> norm_num [sol, distIn]
    · cases b <;> norm_num [sol, distIn]
    · intro x hx
      dsimp only
      rw [derivSol, derivSol]
      constructor <;> (norm_num <;> ring)
  · intro C δ hδ
    let ε := min (δ / 2) (1 / (96 * (|C| + 1)))
    have he : 0 < ε := by dsimp [ε]; positivity
    have hed : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hel : ε ≤ 1 / (96 * (|C| + 1)) := min_le_right _ _
    have hc : 0 ≤ |C| := abs_nonneg _
    have he1 : ε ≤ 1 := by
      apply hel.trans
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨ε, he, hed, ?_⟩
    intro hae
    have hor : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
        |sol (1 / ε - 2 * ε) true x - sol (1 / ε) true x| ≤ C :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae
    have hbad : ∀ x ∈ Set.Ioo (1/2 : ℝ) 1,
        C < |sol (1 / ε - 2 * ε) true x - sol (1 / ε) true x| := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hxe : 0 < x / ε := div_pos hx0 he
      have hsmall : 0 ≤ 2 * ε * x := by positivity
      have hfac : ε / 3 ≤ 1 - Real.exp (-(2 * ε * x)) := by
        have hr : Real.exp (-(2 * ε * x)) * (1 + 2 * ε * x) ≤ 1 := by
          calc
            _ ≤ Real.exp (-(2 * ε * x)) * Real.exp (2 * ε * x) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * ε * x)]) (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hb : 1 + 2 * ε * x ≤ 3 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx.2.le)]
        by_contra! hn
        have hm := mul_lt_mul_of_pos_right hn (show 0 < 1 + 2 * ε * x by linarith)
        have hm' := mul_le_mul_of_nonneg_left hb (show 0 ≤ ε / 3 by positivity)
        nlinarith [mul_pos he (show 0 < x - 1/2 by linarith [hx.1])]
      have hexp : (1 / (4 * ε))^2 ≤ Real.exp (x / ε) := by
        have ht : 1 / (4 * ε) ≤ Real.exp (x / ε / 2) := by
          calc
            _ ≤ x / ε / 2 := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx.1.le)]
            _ ≤ _ := by linarith [Real.add_one_le_exp (x / ε / 2)]
        rw [pow_two]
        calc
          _ ≤ Real.exp (x / ε / 2) * Real.exp (x / ε / 2) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have hprod := mul_le_mul hexp hfac (by positivity : 0 ≤ ε / 3) (Real.exp_nonneg (x / ε))
      have hbound : 1 / (48 * ε) ≤ Real.exp (x / ε) * (1 - Real.exp (-(2 * ε * x))) := by
        calc
          _ = (1 / (4 * ε))^2 * (ε / 3) := by field_simp; ring
          _ ≤ _ := hprod
      have hC : C < 1 / (48 * ε) := by
        have hh := (le_div_iff₀ (by positivity : 0 < 96 * (|C| + 1))).mp hel
        apply (lt_div_iff₀ (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ 48 * ε by positivity)]
      apply hC.trans_le (hbound.trans ?_)
      apply le_abs.mpr
      right
      simp only [sol, distIn, if_true]
      rw [show (1 / ε - 2 * ε) * x = x / ε + -(2 * ε * x) by ring,
        show 1 / ε * x = x / ε by ring, Real.exp_add]
      linarith
    have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ioo (1/2 : ℝ) 1 := by
      filter_upwards [hor] with x hx hx'
      exact (not_lt_of_ge (hx ⟨by linarith [hx'.1], hx'.2⟩)) (hbad x hx')
    have hzero := ae_iff.mp hz
    simp only [not_not] at hzero
    change volume (Set.Ioo (1/2 : ℝ) 1) = 0 at hzero
    rw [Real.volume_Ioo] at hzero
    norm_num at hzero
