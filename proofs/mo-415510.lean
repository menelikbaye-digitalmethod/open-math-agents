import OMAStatements.S_mo_415510
import Mathlib

open OMA.S_mo_415510 Set

noncomputable def g (x t : ℝ) := 1 / Real.sqrt (1 - x^2 * Real.sin t ^ 2)
private theorem rad_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) (t : ℝ) :
    0 < 1 - x^2 * Real.sin t ^ 2 := by
  have hm := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) (sq_nonneg x)
  nlinarith [mul_pos hx (sub_pos.mpr hx')]
private theorem gc {x : ℝ} (hx : 0 < x) (hx' : x < 1) : Continuous (g x) := by
  unfold g
  exact continuous_const.div ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt) (fun t => Real.sqrt_ne_zero'.mpr (rad_pos hx hx' t))
private theorem kp {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < K x := by
  change 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), g x t
  refine intervalIntegral.integral_pos (by positivity) (gc hx hx').continuousOn ?_ ?_
  · intro t ht; exact (div_pos one_pos (Real.sqrt_pos.2 (rad_pos hx hx' t))).le
  · exact ⟨0, ⟨le_rfl, by positivity⟩, div_pos one_pos (Real.sqrt_pos.2 (rad_pos hx hx' 0))⟩
private theorem gm {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi) : g x t < g y t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y + x by linarith)]
  have hh := mul_lt_mul_of_pos_right hsq (pow_pos hs 2)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (rad_pos (hx.trans hxy) hy t)) (Real.sqrt_lt_sqrt (rad_pos (hx.trans hxy) hy t).le (by linarith))
private theorem km {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : K x < K y := by
  change (∫ t in (0 : ℝ)..(Real.pi / 2), g x t) < ∫ t in (0 : ℝ)..(Real.pi / 2), g y t
  rw [← sub_pos, ← intervalIntegral.integral_sub ((gc (hx.trans hxy) hy).intervalIntegrable _ _) ((gc hx (hxy.trans hy)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_pos (by positivity) ((gc (hx.trans hxy) hy).sub (gc hx (hxy.trans hy))).continuousOn ?_ ?_
  · intro t ht
    exact (sub_pos.mpr (gm hx hxy hy ht.1 (by linarith [ht.2, Real.pi_pos]))).le
  · refine ⟨Real.pi/4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    exact sub_pos.mpr (gm hx hxy hy (by positivity) (by linarith [Real.pi_pos]))
private theorem comp_bounds {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < Real.sqrt (1 - x^2) ∧ Real.sqrt (1 - x^2) < 1 := by
  have h : 0 < 1 - x^2 := by nlinarith [mul_pos hx (sub_pos.mpr hx')]
  exact ⟨Real.sqrt_pos.2 h, by simpa using Real.sqrt_lt_sqrt h.le (show 1 - x^2 < 1 by nlinarith [sq_pos_of_pos hx])⟩
private theorem rm : StrictAntiOn ratio (Ioo 0 1) := by
  intro x hx y hy hxy
  have xb := comp_bounds hx.1 hx.2
  have yb := comp_bounds hy.1 hy.2
  have hs : Real.sqrt (1 - y^2) < Real.sqrt (1 - x^2) := by
    apply Real.sqrt_lt_sqrt (by nlinarith [mul_pos hy.1 (sub_pos.mpr hy.2)])
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y + x by linarith [hx.1])]
  have h₁ := km yb.1 hs xb.2
  have h₂ := km hx.1 hxy hy.2
  have hp := kp hx.1 hx.2
  have hq := kp hy.1 hy.2
  have hr := kp yb.1 yb.2
  unfold ratio
  apply (div_lt_div_iff₀ (pow_pos hq 2) (pow_pos hp 2)).2
  exact mul_lt_mul'' (pow_lt_pow_left₀ h₁ hr.le (by decide)) (pow_lt_pow_left₀ h₂ hp.le (by decide)) (sq_nonneg _) (sq_nonneg _)
private theorem approx (x ε : ℝ) (hε : 0 < ε) : ∃ q : ℚ, |(q : ℝ) - x| < ε := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_415510.main := by
  classical
  rintro ⟨stop, hs⟩
  let x := Real.sqrt (1 / 2 : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x < 1 := by dsimp [x]; simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (1/2:ℝ) < 1)
  have hc : Real.sqrt (1 - x^2) = x := by
    have h : x^2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    rw [h]; norm_num [x]
  have hrat : PosRat (ratio x) := by
    refine ⟨1, by norm_num, ?_⟩
    simp [ratio, hc, ne_of_gt (kp hx hx')]
  choose a ha using fun n : ℕ => approx x ((1 / 2 : ℝ)^n / 2) (by positivity)
  have han : Name a x := fun n => (ha n).le.trans (div_le_self (by positivity) (by norm_num))
  obtain ⟨⟨n,b,hb⟩,hcorrect⟩ := hs x a hx hx' han
  have hbt : b = true := (hcorrect n b hb).2 hrat
  let ε : ℝ := min (1-x) ((1/2:ℝ)^n / 2)
  have he : 0 < ε := lt_min (by linarith) (by positivity)
  have hsub : Ioo x (x+ε) ⊆ Ioo (0:ℝ) 1 := by
    intro y hy
    exact ⟨hx.trans hy.1, hy.2.trans_le (by have := min_le_left (1-x) ((1/2:ℝ)^n / 2); dsimp [ε]; linarith)⟩
  have hbad : ∃ y ∈ Ioo x (x+ε), ¬ PosRat (ratio y) := by
    by_contra! hh
    have hcnt : (Ioo x (x+ε)).Countable := by
      apply countable_of_injective_of_countable_image (rm.injOn.mono hsub)
      apply (countable_range (fun q : ℚ => (q : ℝ))).mono
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, _, hq⟩ := hh y hy
      exact ⟨q,hq⟩
    have hz := hcnt.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
    linarith
  obtain ⟨y,hy,hybad⟩ := hbad
  choose c hc' using fun k : ℕ => approx y ((1 / 2 : ℝ)^k) (by positivity)
  let d (k : ℕ) := if k < n then a k else c k
  have hd : Name d y := by
    intro k
    by_cases hk : k < n
    · simp only [d, if_pos hk]
      have hpow : (1/2:ℝ)^n ≤ (1/2:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.le
      have hdist : |x-y| ≤ ε := by rw [abs_of_neg (sub_neg.mpr hy.1)]; linarith [hy.2]
      calc
        |(a k : ℝ) - y| ≤ |(a k : ℝ) - x| + |x-y| := by
          rw [show (a k : ℝ) - y = ((a k : ℝ) - x) + (x-y) by ring]
          exact abs_add_le _ _
        _ ≤ (1/2:ℝ)^k := by
          have he' : ε ≤ (1/2:ℝ)^n / 2 := min_le_right (1-x) ((1/2:ℝ)^n / 2)
          nlinarith [ha k, hdist, hpow]
    · simpa [d, hk] using (hc' k).le
  have hprefix : List.ofFn (fun i : Fin n => d i) = List.ofFn (fun i : Fin n => a i) := by
    apply congrArg List.ofFn
    funext i
    simp [d, i.isLt]
  exact hybad (((hs y d (hsub hy).1 (hsub hy).2 hd).2 n b (hprefix ▸ hb)).1 hbt)
