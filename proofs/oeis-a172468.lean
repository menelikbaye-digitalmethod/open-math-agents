import OMAStatements.S_oeis_a172468
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a172468

open Real Set

private theorem logTwo_pos : 0 < log 2 := log_pos (by norm_num)

private theorem height_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t < π / 2) :
    0 < height n t := by
  unfold height
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < 2 * π * (n : ℝ) := by positivity
  linarith

private theorem cos_pos' {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 2) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩

private theorem equation_deriv {n : ℕ} (hn : 0 < n) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t < π / 2) :
    HasDerivAt (branchEquation n)
      (height n t / cos t ^ 2 - 2 * tan t + 1 / height n t) t := by
  have hc := cos_pos' h₀ h₁
  have hy := height_pos hn h₁
  have dh : HasDerivAt (height n) (-1) t := by
    unfold height
    convert (hasDerivAt_id' t).const_sub (2 * π * (n : ℝ) + π / 2) using 1
  have dc := (hasDerivAt_cos t).log hc.ne'
  have dy := dh.log hy.ne'
  have dhc := dh.mul (hasDerivAt_tan hc.ne')
  convert ((dhc.add dc).sub dy).add_const (log (log 2 / 2)) using 1 <;>
    first | rfl | (rw [tan_eq_sin_div_cos]; ring)

private theorem equation_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (branchEquation n) (Ico 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht ↦
    (equation_deriv hn ht.1 ht.2).continuousAt.continuousWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  rw [(equation_deriv hn ht'.1 ht'.2).deriv]
  have hc := cos_pos' ht'.1 ht'.2
  have hy := height_pos hn ht'.2
  have hs : 1 / cos t ^ 2 = 1 + tan t ^ 2 := by
    apply (div_eq_iff (pow_ne_zero _ hc.ne')).2
    simpa using (one_add_tan_sq_mul_cos_sq_eq_one hc.ne').symm
  calc
    height n t / cos t ^ 2 - 2 * tan t + 1 / height n t =
        height n t + (height n t * tan t - 1) ^ 2 / height n t := by
      rw [div_eq_mul_one_div, hs]
      field_simp
      ring
    _ > 0 := by positivity

private theorem log_quotient_bound {x a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    log (x / a) ≤ log (b / a) + (x / b - 1) := by
  have he : x / a = b / a * (x / b) := by field_simp
  rw [he, log_mul (div_ne_zero hb.ne' ha.ne') (div_ne_zero hx.ne' hb.ne')]
  gcongr
  exact log_le_sub_one_of_pos (div_pos hx hb)

private theorem log_cos_bound {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 2) :
    -log (cos t) ≤ tan t := by
  have hc := cos_pos' h₀ h₁
  have ht := (le_tan h₀ h₁).trans' h₀
  have hsq := one_add_tan_sq_mul_cos_sq_eq_one hc.ne'
  have hsec : (cos t)⁻¹ ≤ 1 + tan t := by
    have hsecSq : ((cos t)⁻¹) ^ 2 = 1 + tan t ^ 2 := by
      rw [inv_pow, inv_eq_one_div, div_eq_iff (pow_ne_zero _ hc.ne')]
      exact hsq.symm
    nlinarith [sq_nonneg ((cos t)⁻¹ - (1 + tan t))]
  rw [← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr hc)).trans (by linarith)

private theorem equation_lower {n : ℕ} (hn : 0 < n) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t < π / 2) :
    (height n t - 1) * tan t - log (height n t / (log 2 / 2)) ≤ branchEquation n t := by
  unfold branchEquation
  rw [log_div (height_pos hn h₁).ne' (by positivity : log 2 / 2 ≠ 0)]
  linarith [log_cos_bound h₀ h₁]

private theorem log_base_bound {b : ℝ} {k : ℕ}
    (hb : 0 < b) (hk : b / (log 2 / 2) < (2.718 : ℝ) ^ k) :
    log (b / (log 2 / 2)) < k := by
  have h₁ : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.718 : ℝ)) h₁ k
  rw [← exp_nat_mul, mul_one] at h₂
  exact (log_lt_iff_lt_exp (by positivity)).2 (hk.trans_le h₂)

-- The tangent bound reduces the angular estimate to logarithms at four fixed heights.
private theorem equation_pos {n : ℕ} (hn : 0 < n) {t b : ℝ} {k : ℕ}
    (ht : 0 < t) (htπ : t < π / 2) (hb : 1 < b) (hy : b ≤ height n t)
    (hk : b / (log 2 / 2) < (2.718 : ℝ) ^ k)
    (hbt : 1 / b ≤ t) (hkt : (k : ℝ) < (b - 1) * t) : 0 < branchEquation n t := by
  have hb₀ : 0 < b := by linarith
  have hlog := log_quotient_bound (a := log 2 / 2) (by positivity) hb₀ (height_pos hn htπ)
  have hmul : (height n t - b) / b ≤ (height n t - b) * t := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hbt (sub_nonneg.mpr hy)
  rw [sub_div, div_self hb₀.ne'] at hmul
  have hlogb := log_base_bound hb₀ hk
  have hlogY : log (height n t / (log 2 / 2)) < (height n t - 1) * t := by
    linarith
  have htan := mul_le_mul_of_nonneg_left (le_tan ht.le htπ)
    (show 0 ≤ height n t - 1 by linarith)
  linarith [equation_lower hn ht.le htπ]

private theorem height_lower {n j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t < π / 2) :
    (6 : ℝ) * j ≤ height n t := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hpi := mul_le_mul_of_nonneg_right (by linarith [pi_gt_three] : 6 ≤ 2 * π)
    (Nat.cast_nonneg n)
  unfold height
  linarith

private theorem equation_pos_at {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 < t)
    (htπ : t < π / 2) (j k : ℕ) (hj : j ≤ n) (hj₀ : 1 < (6 : ℝ) * j)
    (hkt : (k : ℝ) < (6 * j - 1) * t) (hjt : 1 / ((6 : ℝ) * j) ≤ t)
    (hexp : ((6 : ℝ) * j) / (0.693 : ℝ) * 2 < (2.718 : ℝ) ^ k) :
    0 < branchEquation n t := by
  refine equation_pos hn ht htπ hj₀ (height_lower hj htπ) ?_ hjt hkt
  have : (0.693 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  calc
    _ ≤ ((6 : ℝ) * j) / 0.693 * 2 := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) this.le
    _ < _ := hexp

private theorem cutoff_pos₁ {n : ℕ} (hn : 0 < n) : 0 < branchEquation n (61 / 100) :=
  equation_pos_at hn (by norm_num) (by linarith [pi_gt_three]) 1 3 hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem cutoff_pos₅ {n : ℕ} (hn : 5 ≤ n) : 0 < branchEquation n (1 / 5) :=
  equation_pos_at (by omega) (by norm_num) (by linarith [pi_gt_three]) 5 5 hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem cutoff_pos₂₃ {n : ℕ} (hn : 23 ≤ n) : 0 < branchEquation n (9 / 200) :=
  equation_pos_at (by omega) (by norm_num) (by linarith [pi_gt_three]) 23 6 hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem cutoff_pos₅₀ {n : ℕ} (hn : 50 ≤ n) : 0 < branchEquation n (1 / 40) :=
  equation_pos_at (by omega) (by norm_num) (by linarith [pi_gt_three]) 50 7 hn
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem root_exists {n : ℕ} (hn : 0 < n) :
    ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ branchEquation n t = 0 := by
  let b : ℝ := 61 / 100
  have hb : 0 < b := by norm_num [b]
  have hbπ : b < π / 2 := by linarith [pi_gt_three]
  have hC : ContinuousOn (branchEquation n) (Icc 0 b) := fun t ht ↦
    (equation_deriv hn ht.1 (ht.2.trans_lt hbπ)).continuousAt.continuousWithinAt
  have h₀ : branchEquation n 0 < 0 := by
    have hY : log 2 / 2 < height n 0 := by
      have := height_lower (n := n) (j := 1) hn (show (0 : ℝ) < π / 2 by positivity)
      norm_num at this
      linarith [log_two_lt_d9]
    simpa [branchEquation] using sub_neg.mpr (log_lt_log (by positivity : 0 < log 2 / 2) hY)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb.le hC
    (show 0 ∈ Icc (branchEquation n 0) (branchEquation n b) from
      ⟨h₀.le, (cutoff_pos₁ hn).le⟩)
  exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; linarith), ht.2.trans_lt hbπ, he⟩

private theorem root_lt {n : ℕ} (hn : 0 < n) {t b : ℝ} (ht₀ : 0 < t)
    (htπ : t < π / 2) (ht : branchEquation n t = 0)
    (hb₀ : 0 < b) (hbπ : b < π / 2) (hb : 0 < branchEquation n b) : t < b :=
  (equation_strictMono hn).lt_iff_lt ⟨ht₀.le, htπ⟩ ⟨hb₀.le, hbπ⟩ |>.1 (ht.symm ▸ hb)

noncomputable section

private def rate : ℝ := (log 2)⁻¹

private theorem rate_lower : 1.442695040 < rate := by
  rw [rate, inv_eq_one_div, lt_div_iff₀ logTwo_pos]
  linarith [log_two_lt_d9]

private theorem rate_upper : rate < 1.442695042 := by
  rw [rate, inv_eq_one_div, div_lt_iff₀ logTwo_pos]
  linarith [log_two_gt_d9]

private def position (n : ℕ) : ℝ := Int.fract (((n : ℝ) + 2) * rate)

private def width (t : ℝ) : ℝ := (7 / 4 + t / (2 * π)) * rate - 5 / 2

private theorem width_lower {t : ℝ} (ht : 0 ≤ t) : 0.024 < width t := by
  have h : 0 ≤ t / (2 * π) * rate := by
    exact mul_nonneg (by positivity) (by linarith [rate_lower])
  unfold width
  rw [add_mul]
  linarith [rate_lower]

private theorem width_upper {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    width t ≤ (7 / 4 + b / 6) * 1.442695042 - 5 / 2 := by
  have h : t / (2 * π) ≤ b / 6 := calc
    _ ≤ t / 6 := div_le_div_of_nonneg_left ht (by norm_num) (by linarith [pi_gt_three])
    _ ≤ _ := by linarith
  have h₀ : 0 ≤ b := ht.trans htb
  unfold width
  exact sub_le_sub_right
    (mul_le_mul (by linarith) rate_upper.le (by linarith [rate_lower]) (by positivity)) _

private theorem floor_test {x c : ℝ} (_hc₀ : 0 < c) (hc₁ : c < 1) :
    ⌊x⌋ - 2 - ⌊x - c - 2⌋ = 1 ↔ Int.fract x < c := by
  have hx : x - c - 2 = x - c + ((-2 : ℤ) : ℝ) := by push_cast; ring
  rw [hx, Int.floor_add_intCast]
  have he : (⌊x⌋ - 2 - (⌊x - c⌋ + -2) = 1) ↔ ⌊x - c⌋ = ⌊x⌋ - 1 := by omega
  rw [he, Int.floor_eq_iff]
  push_cast
  have hfloor := Int.floor_le x
  unfold Int.fract
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

private theorem member_iff {n : ℕ} :
    member n ↔ 0 < n ∧ ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ branchEquation n t = 0 ∧
      position n < width t := by
  unfold member
  constructor
  all_goals
    rintro ⟨hn, t, ht₀, htπ, he, h⟩
    have ht := root_lt hn ht₀ htπ he (by norm_num) (by linarith [pi_gt_three]) (cutoff_pos₁ hn)
    have hw₀ : 0 < width t := by linarith [width_lower ht₀.le]
    have hw₁ : width t < 1 := by
      have hb := width_upper ht₀.le ht.le
      linarith
    have hx : ((n : ℝ) + 2) / log 2 = ((n : ℝ) + 2) * rate := by rw [rate, div_eq_mul_inv]
    have hy : height n t / (2 * π * log 2) + 1 / 2 =
        ((n : ℝ) + 2) * rate - width t - 2 := by
      unfold height width rate
      field_simp [pi_ne_zero, logTwo_pos.ne']
      ring
    refine ⟨hn, t, ht₀, htπ, he, ?_⟩
  · rw [hx, hy] at h
    exact (floor_test hw₀ hw₁).mp h
  · rw [hx, hy]
    exact (floor_test hw₀ hw₁).mpr h

private theorem member_of_small {n : ℕ} (hn : 0 < n) (h : position n < 0.024) :
    member n := by
  obtain ⟨t, ht₀, htπ, ht⟩ := root_exists hn
  exact member_iff.mpr ⟨hn, t, ht₀, htπ, ht, h.trans (width_lower ht₀.le)⟩

private def rationalPosition (n : ℕ) : ℚ :=
  Int.fract ((n : ℚ) * 1.442695041)

-- The rational parts of the first 61 multiples suffice for the initial terms and all gaps.
private theorem rational_checks :
    ∀ i : Fin 62, 0 < i.val →
      (0.000001 < rationalPosition i.val ∧ rationalPosition i.val < 0.999999) ∧
      (3 ≤ i.val → i.val ≤ 6 → 0.180001 < rationalPosition i.val) ∧
      (7 ≤ i.val → i.val ≤ 24 → 0.075001 < rationalPosition i.val) ∧
      (25 ≤ i.val → i.val ≤ 51 → 0.035701 < rationalPosition i.val) ∧
      (i.val ≠ 9 → i.val ≠ 52 → i.val ≠ 61 →
        0.031001 < rationalPosition i.val ∧ rationalPosition i.val < 0.968999) := by
  decide +kernel

private theorem fract_approx {n : ℕ} (hn : 0 < n) (hN : n ≤ 61) :
    |Int.fract ((n : ℝ) * rate) - (rationalPosition n : ℝ)| ≤ 0.000001 := by
  let q : ℚ := (n : ℚ) * 1.442695041
  let x : ℝ := (n : ℝ) * rate
  have hq : (q : ℝ) = (n : ℝ) * 1.442695041 := by norm_num [q]
  have he : |x - (q : ℝ)| ≤ 0.000001 := by
    change |(n : ℝ) * rate - (q : ℝ)| ≤ _
    rw [hq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hr : |rate - 1.442695041| ≤ 0.000000001 := by
      rw [abs_le]
      constructor <;> linarith [rate_lower, rate_upper]
    have hN' : (n : ℝ) ≤ 61 := by exact_mod_cast hN
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)).trans (by linarith)
  obtain ⟨h₀, h₁⟩ := (rational_checks ⟨n, by omega⟩ hn).1
  have hb₀ : (0.000001 : ℝ) < (rationalPosition n : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₀
  have hb₁ : (rationalPosition n : ℝ) < 0.999999 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₁
  have hrat : (rationalPosition n : ℝ) = (q : ℝ) - ((⌊q⌋ : ℤ) : ℝ) := by
    change (↑(q - (⌊q⌋ : ℤ)) : ℝ) = _
    push_cast
    rfl
  rw [hrat] at hb₀ hb₁
  have hf : ⌊x⌋ = ⌊q⌋ := by
    obtain ⟨he₀, he₁⟩ := abs_le.mp he
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [show (n : ℝ) * rate = x from rfl, Int.fract, hf, hrat]
  rw [show x - (⌊q⌋ : ℤ) - ((q : ℝ) - (⌊q⌋ : ℤ)) = x - (q : ℝ) by ring]
  exact he

private theorem fifty_le_of_member {n : ℕ} (h : member n) : 50 ≤ n := by
  obtain ⟨hn, t, ht₀, htπ, ht, hpos⟩ := member_iff.mp h
  by_contra! hN
  let i : Fin 62 := ⟨n + 2, by omega⟩
  obtain ⟨_, h₁, h₅, h₂₃, _⟩ := rational_checks i (by dsimp [i]; omega)
  have hp := fract_approx (n := n + 2) (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at hp
  change |position n - (rationalPosition (n + 2) : ℝ)| ≤ 0.000001 at hp
  have hp₀ := (abs_le.mp hp).1
  rcases lt_or_ge n 5 with hn₅ | hn₅
  · have hi : (0.180001 : ℝ) < (rationalPosition (n + 2) : ℝ) := by
      simpa [i] using (Rat.cast_lt (K := ℝ)).mpr
        (h₁ (by dsimp [i]; omega) (by dsimp [i]; omega))
    have ht' := root_lt hn ht₀ htπ ht (by norm_num) (by linarith [pi_gt_three]) (cutoff_pos₁ hn)
    linarith [width_upper ht₀.le ht'.le]
  · rcases lt_or_ge n 23 with hn₂₃ | hn₂₃
    · have hi : (0.075001 : ℝ) < (rationalPosition (n + 2) : ℝ) := by
        simpa [i] using (Rat.cast_lt (K := ℝ)).mpr
          (h₅ (by dsimp [i]; omega) (by dsimp [i]; omega))
      have ht' := root_lt hn ht₀ htπ ht (by norm_num) (by linarith [pi_gt_three])
        (cutoff_pos₅ hn₅)
      linarith [width_upper ht₀.le ht'.le]
    · have hi : (0.035701 : ℝ) < (rationalPosition (n + 2) : ℝ) := by
        simpa [i] using (Rat.cast_lt (K := ℝ)).mpr
          (h₂₃ (by dsimp [i]; omega) (by dsimp [i]; omega))
      have ht' := root_lt hn ht₀ htπ ht (by norm_num) (by linarith [pi_gt_three])
        (cutoff_pos₂₃ hn₂₃)
      linarith [width_upper ht₀.le ht'.le]

private theorem position_lt {n : ℕ} (h : member n) : position n < 0.031 := by
  have hn := fifty_le_of_member h
  obtain ⟨hn₀, t, ht₀, htπ, ht, hx⟩ := member_iff.mp h
  have ht' := root_lt hn₀ ht₀ htπ ht (by norm_num) (by linarith [pi_gt_three]) (cutoff_pos₅₀ hn)
  linarith [width_upper ht₀.le ht'.le]

private theorem position_add {m k : ℕ} {j : ℤ} {s : ℝ}
    (hs : (k : ℝ) * rate = (j : ℝ) + s)
    (h₀ : 0 ≤ position m + s) (h₁ : position m + s < 1) :
    position (m + k) = position m + s := by
  unfold position at *
  apply Int.fract_eq_iff.mpr
  refine ⟨h₀, h₁, ⟨⌊((m : ℝ) + 2) * rate⌋ + j, ?_⟩⟩
  rw [Nat.cast_add, Int.cast_add, Int.fract]
  linarith

private theorem next_exists {m : ℕ} (hm : member m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 61 ∧ member (m + k) := by
  let a : ℝ := 13 - 9 * rate
  let b : ℝ := 52 * rate - 75
  have ha : 0.015 < a := by dsimp [a]; linarith [rate_upper]
  have hab : a < b := by dsimp [a, b]; linarith [rate_lower]
  have hb : b < 0.024 := by dsimp [b]; linarith [rate_upper]
  have hx : 0 ≤ position m := Int.fract_nonneg _
  have hx' := position_lt hm
  by_cases hh : a ≤ position m
  · have he : position (m + 9) = position m - a := by
      simpa [sub_eq_add_neg] using
        (position_add (m := m) (k := 9) (j := 13) (s := -a) (by
          push_cast; dsimp [a]; ring) (by linarith) (by linarith))
    exact ⟨9, by decide, by decide, member_of_small (by omega) (by linarith)⟩
  · have he : position (m + 61) = position m + (b - a) :=
      position_add (k := 61) (j := 88) (by push_cast; dsimp [a, b]; ring)
        (by linarith) (by linarith)
    exact ⟨61, by decide, by decide, member_of_small (by omega) (by linarith)⟩

private theorem gap_allowed {m k : ℕ} (hm : member m) (hn : member (m + k))
    (hk : 0 < k) (hK : k ≤ 61) : k = 9 ∨ k = 52 ∨ k = 61 := by
  by_contra! h
  obtain ⟨h₀, h₁⟩ := (rational_checks ⟨k, by omega⟩ hk).2.2.2.2 h.1 h.2.1 h.2.2
  have hb₀ : (0.031001 : ℝ) < (rationalPosition k : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₀
  have hb₁ : (rationalPosition k : ℝ) < 0.968999 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h₁
  have ha := abs_le.mp (fract_approx hk hK)
  have hx₀ : 0 ≤ position m := Int.fract_nonneg _
  have hy₀ : 0 ≤ position (m + k) := Int.fract_nonneg _
  have hx := position_lt hm
  have hy := position_lt hn
  obtain ⟨z, hz⟩ := Int.fract_add (((m : ℝ) + 2) * rate) ((k : ℝ) * rate)
  rw [show ((m : ℝ) + 2) * rate + (k : ℝ) * rate =
      (((m + k : ℕ) : ℝ) + 2) * rate by push_cast; ring] at hz
  change position (m + k) - position m - Int.fract ((k : ℝ) * rate) = (z : ℝ) at hz
  have hz₀ : (-1 : ℝ) < (z : ℝ) := by linarith [ha.2]
  have hz₁ : (z : ℝ) < 0 := by linarith [ha.1]
  have hzi₀ : (-1 : ℤ) < z := by exact_mod_cast hz₀
  have hzi₁ : z < 0 := by exact_mod_cast hz₁
  omega

end

end OMA.S_oeis_a172468

open OMA.S_oeis_a172468 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172468.main := by
  intro m n hm hn hmn hbetween
  obtain ⟨k, hk, hK, hhit⟩ := next_exists hm
  have hle : n ≤ m + k := by
    by_contra! h
    exact hbetween (m + k) (by omega) h hhit
  have he : m + (n - m) = n := by omega
  exact gap_allowed hm (he.symm ▸ hn) (by omega) (by omega)
