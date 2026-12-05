import OMAStatements.S_mo_507714
import Mathlib
open MeasureTheory Set Filter
open OMA.S_mo_507714
private theorem series (ε : ℝ) (he : 0 < ε) (u : ℝ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n *
      Real.exp (-((u - Real.log (n : ℝ)) ^ 2) / (4 * ε))) := by
  have H := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  apply H.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max (2 * |u|) (48 * ε)), eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 2 * |u| ≤ Real.log (n : ℝ) := le_trans (le_max_left ..) hn
  have h2 : 48 * ε ≤ Real.log (n : ℝ) := le_trans (le_max_right ..) hn
  have h3 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hs : 12 * ε * Real.log (n : ℝ) ≤ (u - Real.log (n : ℝ)) ^ 2 := by
    have hu := le_abs_self u
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2), mul_nonneg (show 0 ≤ Real.log (n : ℝ) / 2 - u by linarith) (show 0 ≤ 3 * Real.log (n : ℝ) / 2 - u by linarith)]
  have hx : -(u - Real.log (n : ℝ)) ^ 2 / (4 * ε) ≤ -3 * Real.log (n : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (Real.exp_pos _).le)]
  calc
    _ ≤ (n : ℝ) * Real.exp (-3 * Real.log (n : ℝ)) :=
      mul_le_mul (le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_self hn0.le)) (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le hn0.le
    _ = (n : ℝ) ^ (-2 : ℝ) := by
      conv_lhs => rw [← Real.exp_log hn0, ← Real.exp_add]
      rw [Real.rpow_def_of_pos hn0]
      rw [Real.log_exp]
      ring
private theorem lower (a r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) (f : ℝ → ℝ)
    (hf : ∀ u ∈ Icc a (a+r), b ≤ f u) :
    ENNReal.ofReal (b^2 * r) ≤ ∫⁻ u : ℝ, ENNReal.ofReal (f u ^ 2) := by
  calc
    _ = ∫⁻ u : ℝ in Icc a (a+r), ENNReal.ofReal (b^2) := by
      rw [setLIntegral_const, Real.volume_Icc, show a+r-a = r by ring, ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ u : ℝ, (Icc a (a+r)).indicator (fun _ => ENNReal.ofReal (b^2)) u :=
      (lintegral_indicator measurableSet_Icc _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro u
      by_cases hu : u ∈ Icc a (a+r)
      · rw [indicator_of_mem hu]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb (hf u hu) 2)
      · simp [indicator_of_notMem hu]
theorem OMA.solution : type_of% @OMA.S_mo_507714.main := by
  let a : ℝ := Real.log 2
  let b : ℝ := a * Real.exp (-1 / 4)
  let C : ℝ := Real.exp (a + 1) * Real.sqrt (4 * Real.pi) * Real.exp 1
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) (Real.exp_pos _)
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 ((b / (2 * C))^2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have bounds : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ u ∈ Icc a (a + Real.sqrt ε),
      b / 2 ≤ arithmetic ε u ∧ b / 2 ≤ fluctuation ε u := by
    intro ε hε hd u hu
    have hε1 : ε < 1 := hd.trans_le (min_le_left ..)
    have hε2 := hd.trans_le (min_le_right (1 : ℝ) ((b / (2 * C))^2))
    have hr := Real.sq_sqrt hε.le
    have hr0 := Real.sqrt_nonneg ε
    have hr1 : Real.sqrt ε ≤ 1 := by nlinarith
    have hr2 : Real.sqrt ε ≤ b / (2 * C) := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt ε + b / (2 * C) by positivity)]
    have ha : b ≤ arithmetic ε u := by
      have hh : (u - a)^2 ≤ ε := by
        have hl : 0 ≤ u - a := sub_nonneg.mpr hu.1
        have hu' : u - a ≤ Real.sqrt ε := by linarith [hu.2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ Real.sqrt ε + (u - a) by positivity)]
      have hx : -(u-a)^2 / (4 * ε) ≥ -1/4 := by
        apply (le_div_iff₀ (by positivity)).2
        linarith
      have h2 : ArithmeticFunction.vonMangoldt 2 = a := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
      calc
        b ≤ ArithmeticFunction.vonMangoldt 2 * Real.exp (-(u - Real.log ((2 : ℕ) : ℝ))^2 / (4 * ε)) := by
          rw [h2, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (Real.log_nonneg (by norm_num))
        _ ≤ arithmetic ε u := (series ε hε u).le_tsum 2 (fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
    refine ⟨by linarith, ?_⟩
    have hu1 : u ≤ a + 1 := by linarith [hu.2]
    have hh : Real.exp u * (Real.sqrt (4 * Real.pi * ε) * Real.exp ε) ≤ C * Real.sqrt ε := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
      dsimp [C]
      calc
        _ ≤ Real.exp (a+1) * ((Real.sqrt (4*Real.pi) * Real.sqrt ε) * Real.exp 1) := by gcongr
        _ = _ := by ring
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hr2
    dsimp [fluctuation]
    linarith
  refine ⟨series, ⟨(b / 2)^2, δ, by positivity, hδ, ?_⟩, ⟨(b / 2)^2, δ, by positivity, hδ, ?_⟩⟩
  · intro ε hε hd
    exact lower a _ _ (Real.sqrt_nonneg ε) (by positivity) _ (fun u hu => (bounds ε hε hd u hu).1)
  · intro ε hε hd
    exact lower a _ _ (Real.sqrt_nonneg ε) (by positivity) _ (fun u hu => (bounds ε hε hd u hu).2)
