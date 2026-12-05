import OMAStatements.S_mo_332088
import Mathlib
open Set MeasureTheory OMA.S_mo_332088
open scoped Interval
private lemma rootHolder (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : |u^(3/4:ℝ)-v^(3/4:ℝ)| ≤ |u-v|^(3/4:ℝ) := by
  wlog h : v ≤ u generalizing u v
  · simpa only [abs_sub_comm v u, abs_sub_comm (v ^ (3/4:ℝ)) (u ^ (3/4:ℝ))] using this v u hv hu (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv h (by norm_num))), abs_of_nonneg (sub_nonneg.mpr h)]
  have q := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hv (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num : (3/4:ℝ) ≤ 1)
  rw [sub_add_cancel] at q
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332088.main) := by
  intro H
  obtain ⟨g,M,hM,hg,he⟩ := H 1 (-1) 2 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ => t^(3/4:ℝ)) (fun _ _ => 0)
    (by intro t ht x hx; exact (hasDerivAt_const x (t ^ (3/4 : ℝ))).hasDerivWithinAt)
    (by
      refine ⟨1, by norm_num, ?_, ?_, ?_⟩
      · intro x hx u hu v hv
        norm_num
        exact rootHolder u v hu.1 hv.1
      · intro x hx u hu v hv
        simp
        positivity
      · intro t ht u hu v hv
        simp
        positivity)
  let δ : ℝ := 1/(4*(M+1))
  have hd : 0 < δ := by
    dsimp [δ]
    positivity
  have hdm : δ*(M+1) = 1/4 := by
    dsimp [δ]
    field_simp
  have hd1 : δ ≤ 1/4 := by
    nlinarith [mul_nonneg hd.le hM]
  let s := δ^4
  let t := (2*δ)^4
  have hs : s ∈ Ioo 0 (1:ℝ) := by
    constructor
    · dsimp [s]
      positivity
    · dsimp [s]
      nlinarith [pow_le_pow_left₀ hd.le hd1 4]
  have ht : t ∈ Ioo s (1:ℝ) := by
    constructor
    · dsimp [s,t]
      nlinarith [pow_pos hd 4]
    · dsimp [t]
      nlinarith [pow_le_pow_left₀ hd.le hd1 4]
  have eqn := he s hs t ht 0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at eqn
  have bd0 : ‖∫ r in s..t, g r 1 - g r 0‖ ≤ M * |t-s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have hr' : r ∈ Icc 0 1 := by
      rw [uIoc_of_le ht.1.le] at hr
      exact ⟨hs.1.le.trans hr.1.le, hr.2.trans ht.2.le⟩
    have hh := hg r hr' 1 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa [Real.norm_eq_abs] using hh
  have bd : |∫ r in s..t, g r 1 - g r 0| ≤ M*(t-s) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] using bd0
  have hleft : |t^(3/4:ℝ) - s^(3/4:ℝ)| ≤ M*(t-s) := by
    rw [eqn]
    exact bd
  have pw (z : ℝ) (hz : 0 ≤ z) : (z^4)^(3/4:ℝ) = z^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  rw [show t^(3/4:ℝ) = (2*δ)^3 by exact pw _ (by positivity),
      show s^(3/4:ℝ) = δ^3 by exact pw _ hd.le] at hleft
  dsimp [s,t] at hleft
  nlinarith [le_abs_self ((2*δ)^3-δ^3), congrArg (fun x : ℝ => x*δ^3) hdm, pow_pos hd 3]
