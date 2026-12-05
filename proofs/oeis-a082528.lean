import OMAStatements.S_oeis_a082528

/-!
# The stopping time for rounding down to consecutive real powers

Pull the survival condition at step k back through the rounding maps. The
resulting threshold is an iterated ceiling. Dividing each intermediate
threshold by its scale gives an integer height whose increments are monotone
as the steps run backwards.

For each fixed increment, continue the height affinely up to the first
ceiling violation. The crossing locations and heights, divided by the
terminal index, converge. The limiting locations approach zero by divergence
of the harmonic series. A bound on the remaining rounding error then gives
convergence of the normalized threshold. Inverting the threshold gives the
stopping-time asymptotic for every real exponent m > 0.
-/

namespace RoundingThreshold

open OMA.S_oeis_a082528

noncomputable def down (base value : ℝ) : ℝ := base * (⌊value / base⌋ : ℤ)
noncomputable def up (base target : ℝ) : ℝ := base * (⌈target / base⌉ : ℤ)

theorem up_le_iff {base value target : ℝ} (hb : 0 < base) :
    up base target ≤ value ↔ target ≤ down base value := by
  unfold up down
  rw [mul_comm base, ← le_div_iff₀ hb, ← Int.le_floor]
  rw [Int.ceil_le, div_le_iff₀ hb, mul_comm]

theorem nonneg_down {base value : ℝ} (hb : 0 < base) (hv : 0 ≤ value) :
    0 ≤ down base value := by
  unfold down
  exact mul_nonneg hb.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hv hb.le))

theorem down_lt_or_le {base value : ℝ} (hb : 0 < base) :
    0 < down base value ↔ base ≤ down base value := by
  unfold down
  rw [mul_pos_iff_of_pos_left hb]
  conv_rhs => lhs; rw [← mul_one base]
  rw [mul_le_mul_iff_right₀ hb]
  norm_cast

theorem up_bounds {base target : ℝ} (hb : 0 < base) :
    target ≤ up base target ∧ up base target < target + base := by
  unfold up
  have h₁ := Int.le_ceil (target / base)
  have h₂ := Int.ceil_lt_add_one (target / base)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hb.le
  have h₄ := mul_lt_mul_of_pos_left h₂ hb
  rw [mul_div_cancel₀ _ hb.ne'] at h₃
  rw [mul_add, mul_div_cancel₀ _ hb.ne', mul_one] at h₄
  exact ⟨h₃, h₄⟩

noncomputable def scale (m : ℝ) (j : ℕ) : ℝ := (j : ℝ) ^ m

theorem scale_pos (m : ℝ) {j : ℕ} (hj : 0 < j) : 0 < scale m j := by
  unfold scale
  positivity

/-- Pull a requirement at step `k+1` back to a minimum starting value. -/
noncomputable def cutoff (m : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => cutoff m k (up (scale m (k + 2)) t)

theorem seq_step {n k : ℕ} {m : ℝ} (hk : 1 ≤ k) :
    xSeq n m (k + 1) = down (scale m (k + 1)) (xSeq n m k) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem cutoff_iff (n : ℕ) (m : ℝ) (k : ℕ) (t : ℝ) :
    cutoff m k t ≤ (n : ℝ) ↔ t ≤ xSeq n m (k + 1) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [cutoff, ih, up_le_iff (scale_pos m (by omega)), seq_step (k := k + 1) (by omega)]

theorem seq_nonneg (n k : ℕ) (m : ℝ) : 0 ≤ xSeq n m k := by
  induction k with
  | zero => simp [xSeq]
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp [xSeq]
    · rw [seq_step (by omega)]
      exact nonneg_down (scale_pos m (by omega)) ih

/-- For positive step indices the threshold is exactly the starting value
needed for that step to stay nonzero. -/
noncomputable def threshold (m : ℝ) (k : ℕ) : ℝ :=
  cutoff m (k - 1) (scale m k)

theorem threshold_iff {n k : ℕ} {m : ℝ} (hk : 0 < k) :
    threshold m k ≤ (n : ℝ) ↔ 0 < xSeq n m k := by
  cases k with
  | zero => omega
  | succ k =>
    unfold threshold
    rw [Nat.succ_sub_one, cutoff_iff]
    by_cases h : k = 0
    · subst k
      simp only [Nat.zero_add, scale, Nat.cast_one, Real.one_rpow, xSeq]
      norm_cast
    · conv_rhs => rw [seq_step (by omega : 1 ≤ k)]
      rw [down_lt_or_le (scale_pos m (by omega))]
      rw [seq_step (by omega : 1 ≤ k)]

theorem threshold_lt_iff_zero {n k : ℕ} {m : ℝ} (hk : 0 < k) :
    (n : ℝ) < threshold m k ↔ xSeq n m k = 0 := by
  rw [lt_iff_not_ge, threshold_iff hk]
  exact ⟨fun h => le_antisymm (le_of_not_gt h) (seq_nonneg n k m), by intro h; simp [h]⟩

/-- The backward rounding steps at indices j+1 through j+d, in reverse order. -/
noncomputable def trail (m : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, t => t
  | d + 1, j, t => up (scale m (j + 1)) (trail m d (j + 1) t)

theorem trail_snoc (m : ℝ) (d j : ℕ) (t : ℝ) :
    trail m (d + 1) j t =
      trail m d j (up (scale m (j + d + 1)) t) := by
  induction d generalizing j with
  | zero => simp [trail]
  | succ d ih =>
    rw [trail, ih, trail]
    congr 4
    omega

theorem cutoff_eq_trail (m : ℝ) (k : ℕ) (t : ℝ) :
    cutoff m k t = trail m k 1 t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [cutoff, ih, trail_snoc]
    congr 3
    omega

theorem trail_add (m : ℝ) (d e j : ℕ) (t : ℝ) :
    trail m (d + e) j t = trail m d j (trail m e (j + d) t) := by
  induction d generalizing j with
  | zero => simp [trail]
  | succ d ih =>
    rw [show d + 1 + e = (d + e) + 1 by omega]
    simp only [trail]
    rw [ih]
    congr 3
    omega

theorem scale_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (scale m) := by
  intro i j hij
  apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) hm

/-- The lower-index part of the backward rounding can change the answer
by at most the number of steps times the largest scale in that part. -/
theorem trail_error (m : ℝ) (hm : 0 ≤ m) (d j : ℕ) (t : ℝ) :
    t ≤ trail m d j t ∧ trail m d j t ≤ t + d * scale m (j + d) := by
  induction d generalizing j with
  | zero => simp [trail]
  | succ d ih =>
    simp only [trail, Nat.cast_add, Nat.cast_one]
    have h := up_bounds (target := trail m d (j + 1) t)
      (scale_pos m (j := j + 1) (by omega))
    obtain ⟨lower, upper⟩ := ih (j + 1)
    have hmono := scale_mono hm (show j + 1 ≤ j + (d + 1) by omega)
    have he : scale m (j + 1 + d) = scale m (j + (d + 1)) := by
      congr 1
      omega
    rw [he] at upper
    exact ⟨lower.trans h.1, by
      have := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [h.2, upper, hmono]⟩

/-- Integer backward levels. The initial index is j and the terminal index is j+d. -/
noncomputable def level (m : ℝ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | d + 1, j => ⌈(scale m (j + 1) / scale m j) * (level m d (j + 1) : ℝ)⌉

theorem backward_scaled (m : ℝ) (d j : ℕ) (hj : 0 < j) :
    scale m j * (level m d j : ℝ) = trail m d (j - 1) (scale m (j + d)) := by
  induction d generalizing j with
  | zero => simp [level, trail]
  | succ d ih =>
    have tail : trail m d j (scale m (j + 1 + d)) =
        scale m (j + 1) * (level m d (j + 1) : ℝ) := by
      simpa using (ih (j + 1) (by omega)).symm
    rw [level, trail, show j - 1 + 1 = j by omega,
      show j + (d + 1) = (j + 1) + d by omega, tail]
    unfold up
    congr 3
    ring

theorem backward_increment (m : ℝ) (d j : ℕ) :
    level m (d + 1) j = level m d (j + 1) +
      ⌈(scale m (j + 1) / scale m j - 1) * (level m d (j + 1) : ℝ)⌉ := by
  rw [level]
  have h :
      (scale m (j + 1) / scale m j) * (level m d (j + 1) : ℝ) =
        (scale m (j + 1) / scale m j - 1) * (level m d (j + 1) : ℝ) +
        (level m d (j + 1) : ℝ) := by ring
  rw [h, Int.ceil_add_intCast, add_comm]

theorem level_lower {m : ℝ} (hm : 0 < m) (d j : ℕ) (hj : 0 < j) :
    (d : ℤ) + 1 ≤ level m d j := by
  induction d generalizing j with
  | zero => simp [level]
  | succ d ih =>
    have hl := ih (j + 1) (by omega)
    have hratio : 1 < scale m (j + 1) / scale m j := by
      apply (lt_div_iff₀ (scale_pos m hj)).2
      rw [one_mul]
      exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self j) hm
    rw [backward_increment]
    have hp : 0 < (scale m (j + 1) / scale m j - 1) * (level m d (j + 1) : ℝ) := by
      apply mul_pos (sub_pos.mpr hratio)
      exact_mod_cast (show (0 : ℤ) < level m d (j + 1) by omega)
    have hc := hp.trans_le (Int.le_ceil _)
    have hc' : (0 : ℤ) < ⌈(scale m (j + 1) / scale m j - 1) *
        (level m d (j + 1) : ℝ)⌉ := by exact_mod_cast hc
    omega

theorem threshold_integer_from_split (m : ℝ) (d j : ℕ) (hj : 0 < j) :
    (⌈threshold m (j + d)⌉ : ℝ) = trail m (j - 1) 0 (scale m j * (level m d j : ℝ)) := by
  have hs : scale m 1 = 1 := by simp [scale]
  have hp := scale_pos m (j := j + d) (by omega)
  have hself : up (scale m (j + d)) (scale m (j + d)) = scale m (j + d) := by
    simp [up, div_self hp.ne']
  calc
    _ = up (scale m 1) (threshold m (j + d)) := by simp [up, hs]
    _ = trail m ((j - 1) + (d + 1)) 0 (scale m (j + d)) := by
      rw [threshold, cutoff_eq_trail]
      have hi : (j - 1) + (d + 1) = (j + d - 1) + 1 := by omega
      rw [hi, trail]
    _ = _ := by
      rw [trail_add, zero_add, trail_snoc,
        show j - 1 + d + 1 = j + d by omega, hself]
      rw [backward_scaled m d j hj]

theorem integer_threshold_lower {m : ℝ} (hm : 0 < m) (d j : ℕ) (hj : 0 < j) :
    scale m j * (d + 1 : ℕ) ≤ (↑⌈threshold m (j + d)⌉ : ℝ) := by
  rw [threshold_integer_from_split m d j hj]
  calc
    scale m j * (d + 1 : ℕ) ≤ scale m j * (level m d j : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast level_lower hm d j hj) (scale_pos m hj).le
    _ ≤ _ := (trail_error m hm.le _ _ _).1

open Filter
open scoped Topology

theorem down_le {base value : ℝ} (hb : 0 < base) : down base value ≤ value := by
  unfold down
  simpa [mul_div_cancel₀ _ hb.ne'] using
    mul_le_mul_of_nonneg_left (Int.floor_le (value / base)) hb.le

theorem seq_decreasing (n : ℕ) (m : ℝ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    xSeq n m k ≤ xSeq n m j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [seq_step (hj.trans hk)]
    exact (down_le (scale_pos m (by omega))).trans ih

theorem a_spec {m : ℝ} (hm : 0 < m) (n : ℕ) :
    1 ≤ a n m ∧ xSeq n m (a n m) = 0 := by
  have low := integer_threshold_lower hm n 1 (by omega)
  simp only [scale, Nat.cast_one, Real.one_rpow, one_mul] at low
  have hi : (n : ℤ) < ⌈threshold m (1 + n)⌉ := by
    have hl : (n : ℝ) < (↑⌈threshold m (1 + n)⌉ : ℝ) := by
      exact lt_of_lt_of_le (by push_cast; linarith) low
    exact_mod_cast hl
  have ht : (n : ℝ) < threshold m (1 + n) := by
    by_contra! h
    have hc := (Int.ceil_le (z := (n : ℤ))).mpr (by exact_mod_cast h)
    omega
  have hz : xSeq n m (1 + n) = 0 := (threshold_lt_iff_zero (by omega)).mp ht
  exact Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ xSeq n m k = 0}) ⟨1 + n, by omega, hz⟩

theorem eventually_large (m : ℝ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => a n m) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  obtain ⟨N, hN⟩ := exists_nat_ge (threshold m (j + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hp : 0 < xSeq n m (j + 1) :=
    (threshold_iff (by omega)).mp (hN.trans (by exact_mod_cast hn))
  by_contra! hs
  have hspec := a_spec hm n
  have hle := seq_decreasing n m hspec.1 (show a n m ≤ j + 1 by omega)
  rw [hspec.2] at hle
  exact (not_lt_of_ge hle) hp

theorem between_thresholds {m : ℝ} (hm : 0 < m) (n : ℕ)
    (ha : 2 ≤ a n m) :
    threshold m (a n m - 1) ≤ (n : ℝ) ∧ (n : ℝ) < threshold m (a n m) := by
  have hs := a_spec hm n
  refine ⟨?_, (threshold_lt_iff_zero (by omega)).mpr hs.2⟩
  by_contra! hf
  have hz := (threshold_lt_iff_zero (by omega)).mp hf
  have hsmall := Nat.sInf_le
    (s := {k : ℕ | 1 ≤ k ∧ xSeq n m k = 0}) (show 1 ≤ a n m - 1 ∧ _ from ⟨by omega, hz⟩)
  change a n m ≤ a n m - 1 at hsmall
  omega

/-- A positive asymptotic coefficient for the backward threshold gives
the requested asymptotic for the first zero. -/
theorem inverse_from_threshold {m beta : ℝ} (hm : 0 < m) (hb : 0 < beta)
    (hT : Tendsto (fun k : ℕ => threshold m k / (k : ℝ) ^ (m + 1)) atTop (𝓝 beta)) :
    Tendsto (fun n : ℕ => (a n m : ℝ) / (((1 / beta) * (n : ℝ)) ^ (1 / (m + 1))))
      atTop (𝓝 1) := by
  let A (n : ℕ) := a n m
  let B (n : ℕ) := a n m - 1
  let p : ℝ := m + 1
  have hp : 0 < p := by dsimp [p]; linarith
  have hA : Tendsto A atTop atTop := eventually_large m hm
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hA.eventually (eventually_ge_atTop (j + 1))] with n hn
    change j + 1 ≤ A n at hn
    change j ≤ A n - 1
    omega
  have htwo : ∀ᶠ n in atTop, 2 ≤ A n := hA.eventually (eventually_ge_atTop 2)
  have hAreal : Tendsto (fun n => (A n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hratio : Tendsto (fun n => (B n : ℝ) / (A n : ℝ)) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun n => (1 : ℝ) / (A n : ℝ)) atTop (𝓝 0) := by
      have hi : (fun n => (1 : ℝ) / (A n : ℝ)) = (fun n => (A n : ℝ))⁻¹ := by
        funext n
        change (1 : ℝ) / (A n : ℝ) = (A n : ℝ)⁻¹
        rw [one_div]
      rw [hi]
      exact hAreal.inv_tendsto_atTop
    have hdiff := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsmall
    rw [sub_zero] at hdiff
    apply hdiff.congr'
    filter_upwards [htwo] with n hn
    have hpos : 0 < (A n : ℝ) := by exact_mod_cast (show 0 < A n by omega)
    show 1 - (1 : ℝ) / (A n : ℝ) = (B n : ℝ) / (A n : ℝ)
    rw [show ((B n : ℕ) : ℝ) = (A n : ℝ) - 1 by
      change ((A n - 1 : ℕ) : ℝ) = _
      exact_mod_cast Nat.cast_sub (R := ℝ) (show 1 ≤ A n by omega)]
    field_simp
  have hleft := (hT.comp hB).mul (hratio.rpow_const (Or.inr hp.le))
  have hright := hT.comp hA
  have hsqueeze :
      Tendsto (fun n : ℕ => (n : ℝ) / (A n : ℝ) ^ p) atTop (𝓝 beta) := by
    have hleft' : Tendsto (fun n : ℕ => threshold m (B n) / (A n : ℝ) ^ p)
        atTop (𝓝 beta) := by
      rw [Real.one_rpow, mul_one] at hleft
      apply hleft.congr'
      filter_upwards [htwo] with n hn
      have hBpos : 0 < (B n : ℝ) := by
        exact_mod_cast (show 0 < A n - 1 by omega)
      have hApos : 0 < (A n : ℝ) := by exact_mod_cast (show 0 < A n by omega)
      change (threshold m (B n) / (B n : ℝ) ^ p) *
        ((B n : ℝ) / (A n : ℝ)) ^ p = _
      rw [Real.div_rpow hBpos.le hApos.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hBpos _)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft' hright
    · filter_upwards [htwo] with n hn
      exact div_le_div_of_nonneg_right (between_thresholds hm n hn).1 (by positivity)
    · filter_upwards [htwo] with n hn
      exact div_le_div_of_nonneg_right (between_thresholds hm n hn).2.le (by positivity)
  have hinv := (hsqueeze.div_const beta).rpow_const (p := 1 / p) (Or.inr (by positivity))
  rw [div_self hb.ne', Real.one_rpow] at hinv
  have hwhole : Tendsto (fun n : ℕ => (((1 / beta) * (n : ℝ)) ^ (1 / p)) / (A n : ℝ))
      atTop (𝓝 1) := by
    apply hinv.congr'
    filter_upwards [htwo] with n hn
    have hApos : 0 < (A n : ℝ) := by exact_mod_cast (show 0 < A n by omega)
    have he : (n : ℝ) / (A n : ℝ)^p / beta =
        ((1 / beta) * (n : ℝ)) / (A n : ℝ)^p := by ring
    change ((n : ℝ) / (A n : ℝ)^p / beta) ^ (1 / p) = _
    rw [he, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hApos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  simpa [p, A, inv_div] using (hwhole.inv₀ (by norm_num : (1 : ℝ) ≠ 0))

/-- The coefficient determining a backward increment, to first order. -/
theorem scaled_step_limit (m : ℝ) :
    Tendsto (fun j : ℕ => (j : ℝ) * (scale m (j + 1) / scale m j - 1))
      atTop (𝓝 m) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ m) m 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := m) (Or.inl one_ne_zero))
  have hv : Tendsto (fun j : ℕ => ((j : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h := hd.tendsto_slope_zero_right.comp hv
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hratio : (1 + (j : ℝ)⁻¹) = ((j + 1 : ℕ) : ℝ) / j := by
    push_cast
    field_simp
  show ((j : ℝ)⁻¹)⁻¹ • ((1 + (j : ℝ)⁻¹) ^ m - (1 : ℝ)^m) = _
  rw [inv_inv, hratio, Real.div_rpow (by positivity) (by positivity), Real.one_rpow]
  rfl

/-- The integer and real survival thresholds differ by less than one unit. -/
theorem from_integer_limit {m beta : ℝ} (hm : 0 < m)
    (hT : Tendsto (fun k : ℕ => (↑⌈threshold m k⌉ : ℝ) / (k : ℝ) ^ (m + 1))
      atTop (𝓝 beta)) :
    Tendsto (fun k : ℕ => threshold m k / (k : ℝ) ^ (m + 1)) atTop (𝓝 beta) := by
  have hp : 0 < m + 1 := by linarith
  have hInv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun k : ℕ => (k : ℝ) ^ (m + 1)) atTop atTop :=
      (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
    have hi := tendsto_inv_atTop_zero.comp hr
    change Tendsto (fun k : ℕ => ((k : ℝ) ^ (m + 1))⁻¹) atTop (𝓝 0) at hi
    simpa only [one_div] using hi
  have hl := hT.sub hInv
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hT ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) ^ (m+1) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
    change (↑⌈threshold m n⌉ : ℝ) / (n : ℝ) ^ (m + 1) - 1 / (n : ℝ) ^ (m + 1) ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Int.ceil_lt_add_one (threshold m n)]) hn'.le
  · exact Filter.Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (Int.le_ceil _) (by positivity)

theorem conjecture_from_integer_threshold
    (h : ∀ m : ℝ, 0 < m → ∃ beta > 0,
      Tendsto (fun k : ℕ => (↑⌈threshold m k⌉ : ℝ) / (k : ℝ) ^ (m + 1)) atTop (𝓝 beta)) :
    type_of% @OMA.S_oeis_a082528.main := by
  intro m hm
  obtain ⟨beta, hb, ht⟩ := h m hm
  exact ⟨1 / beta, by positivity, inverse_from_threshold hm hb (from_integer_limit hm ht)⟩

/-- A fixed middle index gives a uniform positive lower bound for normalized thresholds. -/
theorem normalized_threshold_lower {m : ℝ} (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop,
      (1 / 3 : ℝ) ^ (m + 1) ≤ (↑⌈threshold m k⌉ : ℝ) / (k : ℝ) ^ (m + 1) := by
  filter_upwards [eventually_ge_atTop 3] with k hk
  let j := k / 2
  let d := k - j
  have hj : 0 < j := by dsimp [j]; omega
  have hsum : j + d = k := by dsimp [j, d]; omega
  have hb := integer_threshold_lower hm d j hj
  rw [hsum] at hb
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hj1 : (k : ℝ) ≤ 3 * (j : ℝ) := by
    exact_mod_cast (show k ≤ 3 * j by dsimp [j]; omega)
  have hd1 : (k : ℝ) ≤ 3 * (d + 1 : ℕ) := by
    exact_mod_cast (show k ≤ 3 * (d + 1) by dsimp [d, j]; omega)
  have h1 : ((k : ℝ) / 3) ^ m ≤ scale m j :=
    Real.rpow_le_rpow (by positivity) (by linarith) hm.le
  have h2 : (k : ℝ) / 3 ≤ (d + 1 : ℕ) := by linarith
  have he : ((k : ℝ) / 3) ^ (m + 1) ≤ (↑⌈threshold m k⌉ : ℝ) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    exact (mul_le_mul h1 h2 (by positivity) (by dsimp [scale]; positivity)).trans hb
  have hdiv : (k : ℝ) / 3 / (k : ℝ) = 1 / 3 := by field_simp
  rw [← hdiv, Real.div_rpow (by positivity) hkpos.le]
  exact div_le_div_of_nonneg_right he (by positivity)

/-- Arbitrarily accurate limiting phase samples imply a limit of the whole sequence. -/
theorem converges_from_phase_samples (u : ℕ → ℝ) (sample : ℕ → ℕ → ℝ)
    (limit error : ℕ → ℝ)
    (hphase : ∀ r, Tendsto (sample r) atTop (𝓝 (limit r)))
    (herror : Tendsto error atTop (𝓝 0))
    (hclose : ∀ r, ∀ᶠ k in atTop, dist (u k) (sample r k) ≤ error r) :
    ∃ beta, Tendsto u atTop (𝓝 beta) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.2
  intro e he
  have he4 : 0 < e / 4 := by positivity
  obtain ⟨r, hr⟩ := (herror.eventually (gt_mem_nhds he4)).exists
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose r)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 (hphase r) (e / 4) he4
  refine ⟨max K J, fun i hi j hj => ?_⟩
  have hci := hK i ((le_max_left K J).trans hi)
  have hcj := hK j ((le_max_left K J).trans hj)
  have hli := hJ i ((le_max_right K J).trans hi)
  have hlj := hJ j ((le_max_right K J).trans hj)
  have hsum := dist_triangle4 (u i) (sample r i) (limit r) (u j)
  have hend := dist_triangle (limit r) (sample r j) (u j)
  rw [dist_comm (limit r) (sample r j), dist_comm (sample r j) (u j)] at hend
  linarith

theorem conjecture_from_phase_samples
    (h : ∀ m : ℝ, 0 < m → ∃ (sample : ℕ → ℕ → ℝ) (q err : ℕ → ℝ),
      (∀ r, Tendsto (sample r) atTop (𝓝 (q r))) ∧
      Tendsto err atTop (𝓝 0) ∧
      (∀ r, ∀ᶠ k : ℕ in atTop,
        dist ((↑⌈threshold m k⌉ : ℝ) / (k : ℝ) ^ (m + 1)) (sample r k) ≤ err r)) :
    type_of% @OMA.S_oeis_a082528.main := by
  apply conjecture_from_integer_threshold
  intro m hm
  obtain ⟨s, q, e, hq, he, hc⟩ := h m hm
  obtain ⟨beta, hb⟩ := converges_from_phase_samples _ s q e hq he hc
  refine ⟨beta, ?_, hb⟩
  exact (Real.rpow_pos_of_pos (by norm_num : 0 < (1 / 3 : ℝ)) _).trans_le
    (ge_of_tendsto hb (normalized_threshold_lower hm))

theorem phase_approximation {m : ℝ} (hm : 0 < m) {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    dist ((↑⌈threshold m k⌉ : ℝ) / (k : ℝ) ^ (m + 1))
      (((j : ℝ) / (k : ℝ)) ^ m * ((level m (k - j) j : ℝ) / (k : ℝ))) ≤
      ((j : ℝ) / (k : ℝ)) ^ (m + 1) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkpow := Real.rpow_pos_of_pos hk (m + 1)
  let u : ℝ := scale m j * (level m (k - j) j : ℝ)
  have hsplit := threshold_integer_from_split m (k - j) j hj
  rw [Nat.add_sub_of_le hjk] at hsplit
  change (↑⌈threshold m k⌉ : ℝ) = trail m (j - 1) 0 u at hsplit
  have herror := trail_error m hm.le (j - 1) 0 u
  rw [zero_add, ← hsplit] at herror
  have hmono : scale m (j - 1) ≤ scale m j := scale_mono hm.le (by omega)
  have ht : ((j - 1 : ℕ) : ℝ) * scale m (j - 1) ≤ (j : ℝ) ^ (m + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc
      _ ≤ (j : ℝ) * scale m j := mul_le_mul
        (by exact_mod_cast (show j - 1 ≤ j by omega)) hmono (by dsimp [scale]; positivity)
        (by positivity)
      _ = _ := mul_comm _ _
  have hrepr : (((j : ℝ) / (k : ℝ)) ^ m) * ((level m (k - j) j : ℝ) / (k : ℝ)) =
      u / (k : ℝ) ^ (m + 1) := by
    rw [Real.div_rpow (by positivity) hk.le, div_mul_div_comm,
      Real.rpow_add hk, Real.rpow_one]
    rfl
  rw [hrepr, Real.dist_eq, ← sub_div, Real.div_rpow (by positivity) hk.le,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr herror.1) hkpow.le)]
  exact div_le_div_of_nonneg_right (by linarith [herror.2, ht]) hkpow.le

/-- To prove A082528, it suffices to find fixed phases whose relative locations
and levels converge and whose relative locations approach zero. -/
theorem conjecture_from_backward_levels
    (h : ∀ m : ℝ, 0 < m → ∃ (J : ℕ → ℕ → ℕ) (t b : ℕ → ℝ),
      (∀ r, 0 < t r) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ r, ∀ᶠ k in atTop, 0 < J r k ∧ J r k ≤ k) ∧
      (∀ r, Tendsto (fun k : ℕ => (J r k : ℝ) / k) atTop (𝓝 (t r))) ∧
      (∀ r, Tendsto (fun k : ℕ => (level m (k - J r k) (J r k) : ℝ) / k)
        atTop (𝓝 (b r)))) :
    type_of% @OMA.S_oeis_a082528.main := by
  apply conjecture_from_phase_samples
  intro m hm
  obtain ⟨J, t, b, hpos, ht, hJ, hratio, hlevel⟩ := h m hm
  let sample (r k : ℕ) := ((J r k : ℝ) / k) ^ m * ((level m (k - J r k) (J r k) : ℝ) / k)
  refine ⟨sample, fun r => (t r)^m * b r, fun r => (2 * t r) ^ (m + 1), ?_, ?_, ?_⟩
  · intro r
    exact ((hratio r).rpow_const (Or.inr hm.le)).mul (hlevel r)
  · have hp : 0 < m + 1 := by linarith
    simpa [Real.zero_rpow hp.ne'] using
      (ht.const_mul (2 : ℝ)).rpow_const (p := m + 1) (Or.inr hp.le)
  · intro r
    have hlt : ∀ᶠ k in atTop, (J r k : ℝ) / k < 2 * t r :=
      (tendsto_order.1 (hratio r)).2 _ (by linarith [hpos r])
    filter_upwards [hJ r, hlt] with k hk hk'
    refine (phase_approximation hm hk.1 hk.2).trans ?_
    exact Real.rpow_le_rpow (by positivity) hk'.le (by linarith)

noncomputable def increment (m : ℝ) (k j : ℕ) : ℤ :=
  ⌈(scale m (j + 1) / scale m j - 1) * (level m (k - (j + 1)) (j + 1) : ℝ)⌉

theorem backward_factor_pos {m : ℝ} (hm : 0 < m) {j : ℕ} (hj : 0 < j) :
    0 < scale m (j + 1) / scale m j - 1 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ (scale_pos m hj)).2
  rw [one_mul]
  exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self j) hm

theorem backward_factor_antitone {m : ℝ} (hm : 0 < m) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    scale m (j + 1) / scale m j - 1 ≤ scale m (i + 1) / scale m i - 1 := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h : (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) / (i : ℝ) := by
    rw [div_le_div_iff₀ hjp hip]
    push_cast
    have h' : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  simp only [scale, ← Real.div_rpow (by positivity : (0 : ℝ) ≤ ↑(j + 1 : ℕ)) hjp.le,
    ← Real.div_rpow (by positivity : (0 : ℝ) ≤ ↑(i + 1 : ℕ)) hip.le]
  exact sub_le_sub_right (Real.rpow_le_rpow (by positivity) h hm.le) _

theorem backward_level_step {m : ℝ} {j k : ℕ} (hjk : j < k) :
    level m (k - j) j = level m (k - (j + 1)) (j + 1) + increment m k j := by
  rw [show k - j = (k - (j + 1)) + 1 by omega, backward_increment, increment]

theorem increment_pos {m : ℝ} (hm : 0 < m) {j : ℕ} (hj : 0 < j) (k : ℕ) :
    0 < increment m k j := by
  unfold increment
  have hl := level_lower hm (k - (j + 1)) (j + 1) (by omega)
  have hl' : 0 < (level m (k - (j + 1)) (j + 1) : ℝ) := by
    exact_mod_cast (show 0 < level m (k - (j + 1)) (j + 1) by omega)
  have hp := (mul_pos (backward_factor_pos hm hj) hl').trans_le (Int.le_ceil _)
  exact_mod_cast hp

theorem backward_level_antitone {m : ℝ} (hm : 0 < m) {i j k : ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) :
    level m (k - j) j ≤ level m (k - i) i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hp := increment_pos hm (show 0 < j by omega) k
    have hs := backward_level_step (m := m) (show j < k by omega)
    exact (by omega : level m (k - (j + 1)) (j + 1) ≤ level m (k - j) j).trans
      (ih (by omega))

theorem increment_antitone {m : ℝ} (hm : 0 < m) {i j k : ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hjk : j < k) : increment m k j ≤ increment m k i := by
  unfold increment
  apply Int.ceil_mono
  have hlevel := backward_level_antitone hm (show 0 < i + 1 by omega)
    (show i + 1 ≤ j + 1 by omega) (show j + 1 ≤ k by omega)
  have hlevel' : (level m (k - (j + 1)) (j + 1) : ℝ) ≤
      (level m (k - (i + 1)) (i + 1) : ℝ) := by exact_mod_cast hlevel
  apply mul_le_mul (backward_factor_antitone hm hi hij) hlevel'
  · have hl := level_lower hm (k - (j + 1)) (j + 1) (by omega)
    exact_mod_cast (show 0 ≤ level m (k - (j + 1)) (j + 1) by omega)
  · exact (backward_factor_pos hm hi).le

noncomputable def height (m : ℝ) (k j : ℕ) : ℤ := level m (k - j) j

noncomputable def factor (m : ℝ) (j : ℕ) : ℝ := scale m (j + 1) / scale m j - 1

noncomputable def test (m : ℝ) (k j : ℕ) : ℝ :=
  factor m j * (height m k (j + 1) : ℝ)

noncomputable def trialHeight (m : ℝ) (k u r j : ℕ) : ℤ :=
  height m k u + (r : ℤ) * ((u - j : ℕ) : ℤ)

noncomputable def trial (m : ℝ) (k u r j : ℕ) : ℝ :=
  factor m j * (trialHeight m k u r (j + 1) : ℝ)

/-- The highest step at which continuation with the old fixed increment
would violate its ceiling condition. The result is zero if none exists. -/
noncomputable def cross (m : ℝ) (k u r : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 1 u).filter (fun j => (r : ℝ) < trial m k u r j)).sup id

theorem below_cross {m : ℝ} {k u r j : ℕ} (hj : 0 < j) (hju : j < u)
    (h : (r : ℝ) < trial m k u r j) : j ≤ cross m k u r := by
  classical
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hju⟩, h⟩

theorem cross_spec {m : ℝ} {k u r : ℕ} (h : 0 < cross m k u r) :
    0 < cross m k u r ∧ cross m k u r < u ∧
      (r : ℝ) < trial m k u r (cross m k u r) := by
  classical
  let s := (Finset.Ico 1 u).filter (fun j => (r : ℝ) < trial m k u r j)
  have hs : s.Nonempty := by
    by_contra! hn
    change 0 < s.sup id at h
    simp [hn] at h
  have hc : cross m k u r ∈ s := by
    have hh := Finset.sup_mem_of_nonempty (f := id) hs
    simpa [cross, s] using hh
  have hh := Finset.mem_filter.mp hc
  have hr := Finset.mem_Ico.mp hh.1
  exact ⟨by omega, hr.2, hh.2⟩

theorem height_pos {m : ℝ} (hm : 0 < m) {k j : ℕ} (hj : 0 < j) :
    0 < height m k j := by
  have hh := level_lower hm (k - j) j hj
  unfold height
  omega

theorem trial_antitone {m : ℝ} (hm : 0 < m) {k u r i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hu : 0 < u) :
    trial m k u r j ≤ trial m k u r i := by
  have hf := backward_factor_antitone hm hi hij
  have hpos := backward_factor_pos hm hi
  have ht : (trialHeight m k u r (j + 1) : ℝ) ≤ (trialHeight m k u r (i + 1) : ℝ) := by
    unfold trialHeight
    push_cast
    gcongr
  have hnon : 0 ≤ (trialHeight m k u r (j + 1) : ℝ) := by
    unfold trialHeight
    have hh : (0 : ℝ) ≤ (height m k u : ℝ) := by exact_mod_cast (height_pos hm hu).le
    push_cast
    positivity
  exact mul_le_mul hf ht hnon hpos.le

theorem fixed_increment_interval {m : ℝ} (hm : 0 < m) {k u r : ℕ}
    (hku : u ≤ k) (hc : 0 < cross m k u r)
    (hr : (r : ℤ) ≤ increment m k (u - 1)) :
    ∀ j : ℕ, cross m k u r < j → j ≤ u →
      height m k j = trialHeight m k u r j := by
  have hcross := cross_spec hc
  have H : ∀ d : ℕ, d ≤ u - (cross m k u r + 1) →
      height m k (u - d) = trialHeight m k u r (u - d) := by
    intro d
    induction d with
    | zero => intro _; simp [trialHeight]
    | succ d ih =>
      intro hd
      let j := u - (d + 1)
      have hj : 0 < j := by dsimp [j]; omega
      have hju : j < u := by dsimp [j]; omega
      have hprev : height m k (j + 1) = trialHeight m k u r (j + 1) := by
        have hdj : j + 1 = u - d := by dsimp [j]; omega
        rw [hdj]
        exact ih (by omega)
      have hinc : increment m k j = (r : ℤ) := by
        apply le_antisymm
        · change ⌈test m k j⌉ ≤ (r : ℤ)
          apply Int.ceil_le.mpr
          change test m k j ≤ (r : ℝ)
          unfold test
          rw [hprev]
          change trial m k u r j ≤ (r : ℝ)
          by_contra! hb
          have hle := below_cross hj hju hb
          dsimp [j] at hle
          omega
        · exact hr.trans (increment_antitone hm hj (by omega) (by omega))
      change height m k j = trialHeight m k u r j
      change level m (k-j) j = _
      rw [backward_level_step (m := m) (by omega : j < k), hinc]
      change height m k (j + 1) + (r : ℤ) = _
      rw [hprev]
      unfold trialHeight
      rw [show u - j = (u - (j + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
  intro j hj hju
  have h := H (u-j) (by omega)
  rwa [show u - (u - j) = j by omega] at h

theorem test_at_cross {m : ℝ} (hm : 0 < m) {k u r : ℕ}
    (hku : u ≤ k) (hc : 0 < cross m k u r)
    (hr : (r : ℤ) ≤ increment m k (u - 1)) :
    test m k (cross m k u r) = trial m k u r (cross m k u r) := by
  have hs := cross_spec hc
  unfold test trial
  rw [fixed_increment_interval hm hku hc hr _ (by omega) (by omega)]

theorem shift_normalized {J : ℕ → ℕ} {t : ℝ}
    (hJ : Tendsto (fun k : ℕ => (J k : ℝ) / k) atTop (𝓝 t)) :
    Tendsto (fun k : ℕ => ((J k + 1 : ℕ) : ℝ) / k) atTop (𝓝 t) := by
  have hi : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hJ.add hi

theorem index_tends_to_infinity {J : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hJ : Tendsto (fun k : ℕ => (J k : ℝ) / k) atTop (𝓝 t)) :
    Tendsto J atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have hratio := (tendsto_order.1 hJ).1 (t / 2) (by linarith)
  have hkreal : ∀ᶠ k : ℕ in atTop, (N : ℝ) / (t / 2) ≤ (k : ℝ) :=
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) _
  filter_upwards [hratio, hkreal, eventually_ge_atTop 1] with k hratio hkreal hk
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have htp : 0 < t / 2 := by linarith
  have hle : (N : ℝ) ≤ (J k : ℝ) := calc
    (N : ℝ) ≤ (k : ℝ) * (t / 2) := (div_le_iff₀ htp).mp hkreal
    _ ≤ (J k : ℝ) := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hkp).mp hratio).le
  exact_mod_cast hle

theorem trial_limit {m u b t : ℝ} {U J : ℕ → ℕ} (r : ℕ)
    (ht : 0 < t)
    (hU : Tendsto (fun k : ℕ => (U k : ℝ) / k) atTop (𝓝 u))
    (hB : Tendsto (fun k : ℕ => (height m k (U k) : ℝ) / k) atTop (𝓝 b))
    (hJ : Tendsto (fun k : ℕ => (J k : ℝ) / k) atTop (𝓝 t))
    (horder : ∀ᶠ k in atTop, J k + 1 ≤ U k) :
    Tendsto (fun k : ℕ => trial m k (U k) r (J k)) atTop
      (𝓝 (m * (b + r * (u - t)) / t)) := by
  have hJF := index_tends_to_infinity ht hJ
  have hfac : Tendsto (fun k : ℕ => (J k : ℝ) * factor m (J k)) atTop (𝓝 m) :=
    (scaled_step_limit m).comp hJF
  have he := (hfac.mul (hB.add ((hU.sub (shift_normalized hJ)).const_mul (r : ℝ)))).div hJ ht.ne'
  refine he.congr' ?_
  filter_upwards [horder, eventually_ge_atTop 1, tendsto_atTop.1 hJF 1] with k ho hk hj
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hj' : (J k : ℝ) ≠ 0 := by exact_mod_cast (show J k ≠ 0 by omega)
  change ((J k : ℝ) * factor m (J k) *
    ((height m k (U k) : ℝ) / k + (r : ℝ) * ((U k : ℝ) / k - ((J k + 1 : ℕ) : ℝ) / k))) /
    ((J k : ℝ) / k) = trial m k (U k) r (J k)
  unfold trial trialHeight
  push_cast [Nat.cast_sub ho]
  field_simp

noncomputable def probe (t : ℝ) (k : ℕ) : ℕ := ⌊t * k⌋₊

theorem probe_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => (probe t k : ℝ) / k) atTop (𝓝 t) := by
  have hi : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_const_nhds (x := t)).sub hi
  simp only [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h := Nat.lt_floor_add_one (t * (k : ℝ))
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk']
    exact h.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [div_le_iff₀ hk']
    exact Nat.floor_le (mul_nonneg ht (by positivity))

theorem probe_below {t u : ℝ} {U : ℕ → ℕ} (ht : 0 ≤ t) (htu : t < u)
    (hU : Tendsto (fun k : ℕ => (U k : ℝ) / k) atTop (𝓝 u)) :
    ∀ᶠ k : ℕ in atTop, probe t k + 1 ≤ U k := by
  obtain ⟨v, htv, hvu⟩ := exists_between htu
  have hp := (tendsto_order.1 (shift_normalized (probe_limit ht))).2 v htv
  have hU' := (tendsto_order.1 hU).1 v hvu
  filter_upwards [hp, hU', eventually_ge_atTop 1] with k hp hU' hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h : ((probe t k + 1 : ℕ) : ℝ) < (U k : ℝ) :=
    (div_lt_div_iff_of_pos_right hk').mp (hp.trans hU')
  exact_mod_cast h.le

theorem trial_sign {m u b t v : ℝ} {r : ℕ} (hv : 0 < v)
    (hroot : m * (b + r * (u - t)) = r * t) :
    m * (b + r * (u - v)) / v - r = (m + 1) * r * (t - v) / v := by
  rw [sub_eq_iff_eq_add]
  field_simp
  linear_combination hroot

theorem cross_tends {m u b t : ℝ} {U : ℕ → ℕ} {r : ℕ}
    (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (htu : t < u)
    (hU : Tendsto (fun k : ℕ => (U k : ℝ) / k) atTop (𝓝 u))
    (hB : Tendsto (fun k : ℕ => (height m k (U k) : ℝ) / k) atTop (𝓝 b))
    (hroot : m * (b + r * (u - t)) = r * t) :
    Tendsto (fun k : ℕ => (cross m k (U k) r : ℝ) / k) atTop (𝓝 t) := by
  have hpos : 0 < (m + 1) * (r : ℝ) := by positivity
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨v, hv, hvt⟩ := exists_between (show max 0 a < t from max_lt ht ha)
    have hvp : 0 < v := (le_max_left _ _).trans_lt hv
    have hav : a < v := (le_max_right _ _).trans_lt hv
    have horder := probe_below hvp.le (hvt.trans htu) hU
    have htrial := trial_limit r hvp hU hB (probe_limit hvp.le) horder
    have hsign : (r : ℝ) < m * (b + r * (u - v)) / v := by
      have hh := trial_sign hvp hroot (m := m) (r := r)
      have hx := div_pos (mul_pos hpos (sub_pos.mpr hvt)) hvp
      linarith
    have hlarge := (tendsto_order.1 htrial).1 _ hsign
    have hprobe := (tendsto_order.1 (probe_limit hvp.le)).1 a hav
    have hprobePos := tendsto_atTop.1 (index_tends_to_infinity hvp (probe_limit hvp.le)) 1
    filter_upwards [hlarge, hprobe, horder, hprobePos] with k hlarge hprobe horder hprobePos
    have h := below_cross (by omega : 0 < probe v k) (by omega : probe v k < U k) hlarge
    have h' : (probe v k : ℝ) ≤ (cross m k (U k) r : ℝ) := by exact_mod_cast h
    exact hprobe.trans_le (div_le_div_of_nonneg_right h' (by positivity))
  · intro a ha
    obtain ⟨v, htv, hv⟩ := exists_between (show t < min a u from lt_min ha htu)
    have hva : v < a := hv.trans_le (min_le_left _ _)
    have hvu : v < u := hv.trans_le (min_le_right _ _)
    have hvp : 0 < v := ht.trans htv
    have horder := probe_below hvp.le hvu hU
    have htrial := trial_limit r hvp hU hB (probe_limit hvp.le) horder
    have hsign : m * (b + r * (u - v)) / v < (r : ℝ) := by
      have hh := trial_sign hvp hroot (m := m) (r := r)
      have hx := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos (sub_neg.mpr htv)) hvp
      linarith
    have hsmall := (tendsto_order.1 htrial).2 _ hsign
    have hprobe := (tendsto_order.1 (probe_limit hvp.le)).2 a hva
    have hprobePos := tendsto_atTop.1 (index_tends_to_infinity hvp (probe_limit hvp.le)) 1
    filter_upwards [hsmall, hprobe, horder, hprobePos] with k hsmall hprobe horder hprobePos
    have h : cross m k (U k) r ≤ probe v k := by
      by_contra! hl
      have hs := cross_spec (by omega : 0 < cross m k (U k) r)
      have hh := trial_antitone hm (k := k) (r := r) (by omega : 0 < probe v k) hl.le (by omega : 0 < U k)
      exact (not_lt_of_ge (hh.trans hsmall.le)) hs.2.2
    have h' : (cross m k (U k) r : ℝ) ≤ (probe v k : ℝ) := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right h' (by positivity)).trans_lt hprobe

noncomputable def phaseTimes (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => phaseTimes m r * (1 - 1 / ((m + 1) * ((r : ℝ) + 1)))

noncomputable def locations (m : ℝ) : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => cross m k (locations m r k) (r + 1) + 1

theorem phase_denom_gt_one {m : ℝ} (hm : 0 < m) (r : ℕ) :
    1 < (m + 1) * ((r : ℝ) + 1) := by
  have hr : 0 ≤ (r : ℝ) := by positivity
  nlinarith [mul_nonneg hm.le hr]

theorem phase_pos {m : ℝ} (hm : 0 < m) (r : ℕ) : 0 < phaseTimes m r := by
  induction r with
  | zero => simp [phaseTimes]
  | succ r ih =>
    have hd := phase_denom_gt_one hm r
    rw [phaseTimes]
    exact mul_pos ih (sub_pos.2 ((div_lt_one (by linarith : 0 < (m + 1) * ((r : ℝ) + 1))).2 hd))

theorem phase_lt {m : ℝ} (hm : 0 < m) (r : ℕ) :
    phaseTimes m (r + 1) < phaseTimes m r := by
  rw [phaseTimes]
  exact mul_lt_of_lt_one_right (phase_pos hm r) (by
    have hd := phase_denom_gt_one hm r
    have hp : 0 < 1 / ((m + 1) * ((r : ℝ) + 1)) := one_div_pos.2 (by linarith)
    linarith)

theorem phase_balance {m : ℝ} (hm : 0 < m) (r : ℕ) :
    m * ((r : ℝ) * phaseTimes m r / m +
      ((r + 1 : ℕ) : ℝ) * (phaseTimes m r - phaseTimes m (r + 1))) =
      ((r + 1 : ℕ) : ℝ) * phaseTimes m (r + 1) := by
  have hp : m + 1 ≠ 0 := by linarith
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [phaseTimes]
  push_cast
  field_simp
  ring

theorem phase_levels {m : ℝ} (hm : 0 < m) (r : ℕ) :
    (∀ᶠ k in atTop, 0 < locations m r k ∧ locations m r k ≤ k ∧
      ((r + 1 : ℕ) : ℤ) ≤ increment m k (locations m r k - 1)) ∧
    Tendsto (fun k : ℕ => (locations m r k : ℝ) / k) atTop (𝓝 (phaseTimes m r)) ∧
    Tendsto (fun k : ℕ => (height m k (locations m r k) : ℝ) / k)
      atTop (𝓝 ((r : ℝ) * phaseTimes m r / m)) := by
  induction r with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have h := increment_pos hm (show 0 < k - 1 by omega) k
      have hp : (1 : ℤ) ≤ increment m k (k - 1) := by omega
      exact ⟨by simpa [locations] using (show 0 < k by omega), le_rfl, by
        simpa only [locations, Nat.zero_add, Nat.cast_one] using hp⟩
    · apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      simp [locations, hk']
    · simpa [locations, height, level, one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  | succ r ih =>
    obtain ⟨hUvalid, hU, hB⟩ := ih
    have hcross := cross_tends hm (Nat.succ_pos r) (phase_pos hm (r + 1)) (phase_lt hm r)
      hU hB (phase_balance hm r)
    have hlocation := shift_normalized hcross
    have hpositive := tendsto_atTop.1 (index_tends_to_infinity (phase_pos hm (r + 1)) hcross) 1
    refine ⟨?_, hlocation, ?_⟩
    · filter_upwards [hUvalid, hpositive] with k hvalid hc
      have hs := cross_spec (k := k) (u := locations m r k) (r := r + 1) hc
      have htest := test_at_cross hm hvalid.2.1 hc hvalid.2.2
      have hinc : ((r + 1 : ℕ) : ℤ) < increment m k (cross m k (locations m r k) (r + 1)) := by
        change ((r + 1 : ℕ) : ℤ) < ⌈test m k (cross m k (locations m r k) (r + 1))⌉
        rw [Int.lt_ceil, htest, Int.cast_natCast]
        exact hs.2.2
      simp only [locations, Nat.add_sub_cancel]
      exact ⟨by omega, by omega, by omega⟩
    · have hLim := hB.add ((hU.sub hlocation).const_mul ((r + 1 : ℕ) : ℝ))
      rw [show (r : ℝ) * phaseTimes m r / m +
        ((r + 1 : ℕ) : ℝ) * (phaseTimes m r - phaseTimes m (r + 1)) =
        ((r + 1 : ℕ) : ℝ) * phaseTimes m (r + 1) / m from
          (eq_div_iff hm.ne').mpr (by rw [mul_comm]; exact phase_balance hm r)] at hLim
      refine hLim.congr' ?_
      filter_upwards [hUvalid, hpositive, eventually_ge_atTop 1] with k hv hc hk
      let j := cross m k (locations m r k) (r + 1) + 1
      have hju : j ≤ locations m r k := by
        have hs := cross_spec (k := k) (u := locations m r k) (r := r + 1) hc
        dsimp [j]
        omega
      have he := fixed_increment_interval hm hv.2.1 hc hv.2.2 j
        (by dsimp [j]; omega) hju
      change (height m k (locations m r k) : ℝ) / k + ((r + 1 : ℕ) : ℝ) *
        ((locations m r k : ℝ) / k - (j : ℝ) / k) = (height m k j : ℝ) / k
      rw [he]
      unfold trialHeight
      push_cast [Nat.cast_sub hju]
      rw [← sub_div, ← mul_div_assoc, ← add_div]

theorem phase_exp_bound {m : ℝ} (hm : 0 < m) (r : ℕ) :
    phaseTimes m r ≤ Real.exp (-(∑ i ∈ Finset.range r, (1 / ((i : ℝ) + 1))) / (m + 1)) := by
  induction r with
  | zero => simp [phaseTimes]
  | succ r ih =>
    rw [phaseTimes, Finset.sum_range_succ, neg_add, add_div, Real.exp_add]
    refine mul_le_mul ih ?_ (by
      have hd := phase_denom_gt_one hm r
      exact sub_nonneg.2 ((div_lt_one (by linarith : 0 < (m + 1) * ((r : ℝ) + 1))).2 hd).le)
      (Real.exp_nonneg _)
    have he : -(1 / ((r : ℝ) + 1)) / (m + 1) =
        -(1 / ((m + 1) * ((r : ℝ) + 1))) := by
      have hm' : m + 1 ≠ 0 := by linarith
      have hr : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [he]
    simpa [sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-(1 / ((m + 1) * ((r : ℝ) + 1))))

theorem phase_tendsto_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (phaseTimes m) atTop (𝓝 0) := by
  have hH := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hC := hH.atTop_mul_const_of_neg (r := -(m + 1)⁻¹) (by
    exact neg_neg_of_pos (inv_pos.mpr (by linarith)))
  have hE := Real.tendsto_exp_atBot.comp hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun r => (phase_pos hm r).le) ?_
  exact Eventually.of_forall fun r => by
    simpa [Function.comp_def, div_eq_mul_inv, neg_mul, mul_neg] using phase_exp_bound hm r

theorem solution : type_of% @OMA.S_oeis_a082528.main := by
  apply conjecture_from_backward_levels
  intro m hm
  refine ⟨locations m, phaseTimes m, fun r => r * phaseTimes m r / m,
    phase_pos hm, phase_tendsto_zero hm, ?_, ?_, ?_⟩
  · intro r
    exact (phase_levels hm r).1.mono fun k hk => ⟨hk.1, hk.2.1⟩
  · exact fun r => (phase_levels hm r).2.1
  · exact fun r => (phase_levels hm r).2.2

end RoundingThreshold

theorem OMA.solution : type_of% @OMA.S_oeis_a082528.main :=
  RoundingThreshold.solution
