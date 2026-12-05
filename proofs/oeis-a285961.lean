import OMAStatements.S_oeis_a285961

namespace OMA.S_oeis_a285961

open Filter Topology

/-! ### Thue-Morse -/

lemma tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, List.count_cons_self]
  omega

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  omega

/-! ### Letter changes and the factor 01 -/

/-- The number of j < n with t(j) ≠ t(j+1). -/
def ch (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0

lemma ch_succ (n : ℕ) : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma ch_le (n : ℕ) : ch n ≤ n := by
  induction n with
  | zero => simp [ch]
  | succ n ih => rw [ch_succ]; split_ifs <;> omega

lemma ch_two_mul (m : ℕ) : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_succ, ch_succ, ch_succ m]
    rw [tm_even m, tm_odd m, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_even (m + 1)]
    have := tm_le m
    have := tm_le (m + 1)
    push_cast
    split_ifs <;> omega

lemma ch_two_mul_add_one (m : ℕ) : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
  rw [ch_succ, tm_even, tm_odd]
  have := tm_le m
  push_cast
  rw [ch_two_mul]
  split_ifs <;> omega

/-- E(n) = 3 ch(n) - 2n. -/
def E (n : ℕ) : ℤ := 3 * (ch n : ℤ) - 2 * n

lemma E_bound (n : ℕ) : |E n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [E, ch, tm]
    · obtain ⟨m, hmm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by
        rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
      have := ih m (by omega)
      rcases hmm with hm | hm
      · rw [show E n = -E m by unfold E; rw [hm, ch_two_mul]; push_cast; ring, abs_neg, hlog]
        push_cast
        linarith
      · rw [show E n = 1 - E m by unfold E; rw [hm, ch_two_mul_add_one]; push_cast; ring, hlog]
        push_cast
        linarith [abs_sub (1 : ℤ) (E m), (abs_one : |(1 : ℤ)| = 1)]

/-- The number of j < n with t(j) t(j+1) = 01. -/
def c01 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 ∧ tm (j + 1) = 1 then 1 else 0

lemma c01_succ (n : ℕ) : c01 (n + 1) = c01 n + if tm n = 0 ∧ tm (n + 1) = 1 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma two_c01 (n : ℕ) : 2 * c01 n = ch n + tm n := by
  induction n with
  | zero => simp [c01, ch, tm]
  | succ n ih =>
    rw [c01_succ, ch_succ]
    have := tm_le n
    have := tm_le (n + 1)
    split_ifs <;> omega

/-! ### Zeros of t -/

/-- The number of j < n with t(j) = 0. -/
def zc (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 then 1 else 0

lemma zc_succ (n : ℕ) : zc (n + 1) = zc n + if tm n = 0 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma zc_two_mul (m : ℕ) : zc (2 * m) = m := by
  induction m with
  | zero => simp [zc]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, zc_succ, zc_succ, ih, tm_odd, tm_even]
    have := tm_le m
    split_ifs <;> omega

lemma zc_bound (p : ℕ) : p ≤ 2 * zc p + 1 ∧ 2 * zc p ≤ p + 1 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, p = 2 * m ∨ p = 2 * m + 1 := ⟨p / 2, by omega⟩
  · rw [zc_two_mul]; omega
  · rw [zc_succ, zc_two_mul]; split_ifs <;> omega

lemma log_le (k : ℕ) : Nat.log 2 (2 * k + 1) ≤ k := by
  have h : 2 * k + 1 < 2 ^ (k + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h
  omega

/-! ### The scan of 01 -> 1 -/

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 then pos k + 2 else pos k + 1 := rfl

/-- Z(k): the number of zeros among the first k output letters. -/
noncomputable def Z (k : ℕ) : ℕ := Nat.count (fun j => w j = 0) k

lemma Z_succ (k : ℕ) : Z (k + 1) = Z k + if w k = 0 then 1 else 0 := by
  unfold Z
  rw [Nat.count_succ]

/-- Every factor 01 read so far was replaced by 1: k output letters use pos k letters of t. -/
lemma inv (k : ℕ) : k + c01 (pos k) = pos k ∧ Z k + c01 (pos k) = zc (pos k) := by
  induction k with
  | zero => simp [pos, Z, c01, zc]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1
    · have hp : pos (k + 1) = pos k + 2 := by rw [pos_succ, if_pos hm]
      have hc : c01 (pos k + 2) = c01 (pos k) + 1 := by
        rw [c01_succ, c01_succ, if_pos hm, if_neg (by omega)]
      have hzc : zc (pos k + 2) = zc (pos k) + 1 := by
        rw [zc_succ, zc_succ, if_pos hm.1, if_neg (by omega)]
      rw [hp, hc, hzc, Z_succ, show w k = 1 by unfold w; rw [if_pos hm]]
      constructor
      · omega
      · simp only [one_ne_zero, if_false, add_zero]
        omega
    · have hp : pos (k + 1) = pos k + 1 := by rw [pos_succ, if_neg hm]
      have hc : c01 (pos k + 1) = c01 (pos k) := by rw [c01_succ, if_neg hm, add_zero]
      have hw : w k = tm (pos k) := by unfold w; rw [if_neg hm]
      rw [hp, hc, zc_succ, Z_succ, hw]
      split_ifs <;> omega

/-- |8 Z(k) - 2k| <= log2(2k + 1) + 8, and k <= 8 Z(k) + 8. -/
lemma Z_bound (k : ℕ) :
    |8 * (Z k : ℤ) - 2 * k| ≤ Nat.log 2 (2 * k + 1) + 8 ∧ k ≤ 8 * Z k + 8 := by
  obtain ⟨h1, h2⟩ := inv k
  have h2c := two_c01 (pos k)
  have hE := E_bound (pos k)
  have hch := ch_le (pos k)
  have htm := tm_le (pos k)
  have hz := zc_bound (pos k)
  have hp : pos k ≤ 2 * k + 1 := by omega
  have hlog : Nat.log 2 (pos k) ≤ Nat.log 2 (2 * k + 1) := Nat.log_mono_right hp
  have hlk := log_le k
  unfold E at hE
  rw [abs_le] at hE ⊢
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ### From the counting bound to the limit -/

lemma zeros_infinite : (setOf (fun k => w k = 0)).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hcount : ∀ k, Z k ≤ B + 1 := fun k => by
    unfold Z
    rw [Nat.count_eq_card_filter_range]
    refine (Finset.card_le_card (t := Finset.range (B + 1)) fun j hj => ?_).trans_eq (Finset.card_range _)
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB hj.2))
  have := (Z_bound (8 * B + 17)).2
  have := hcount (8 * B + 17)
  omega

lemma a_bound {n : ℕ} (hn : 1 ≤ n) :
    |2 * (a n : ℝ) - 8 * n| ≤ Real.logb 2 (16 * n + 3) + 14 := by
  set k := Nat.nth (fun k => w k = 0) (n - 1) with hk
  have hZ : Z k = n - 1 := Nat.count_nth_of_infinite zeros_infinite (n - 1)
  obtain ⟨h1, h2⟩ := Z_bound k
  rw [hZ] at h1 h2
  have ha : a n = k + 1 := rfl
  have hk2 : k ≤ 8 * n := by omega
  have hlog : (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 (16 * n + 3) :=
    (Real.natLog_le_logb _ _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : 2 * k + 1 ≤ 16 * n + 3)))
  rw [abs_le] at h1
  rw [Nat.cast_pred hn] at h1
  rw [abs_le, ha]
  push_cast
  have h1a : (8 * ((n : ℤ) - 1) - 2 * k : ℝ) ≥ -(Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
    exact_mod_cast h1.1
  have h1b : (8 * ((n : ℤ) - 1) - 2 * k : ℝ) ≤ (Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
    exact_mod_cast h1.2
  push_cast at h1a h1b
  constructor <;> linarith

lemma tendsto_log_div : Tendsto (fun n : ℕ => (Real.logb 2 (16 * n + 3) + 14) / (n : ℝ))
    atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hb : ∀ᶠ n : ℕ in atTop, 0 ≤ (Real.logb 2 (16 * n + 3) + 14) / (n : ℝ) ∧
      (Real.logb 2 (16 * n + 3) + 14) / (n : ℝ) ≤
        (1 / Real.log 2) * (Real.log (n : ℝ) / n) + (Real.log 19 / Real.log 2 + 14) * (1 / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 ≤ Real.logb 2 (16 * n + 3) := Real.logb_nonneg (by norm_num) (by linarith)
    constructor
    · positivity
    · have h7 : Real.log (16 * n + 3) ≤ Real.log 19 + Real.log n := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by nlinarith)
      have hdiv : Real.logb 2 (16 * n + 3) ≤ (Real.log 19 + Real.log n) / Real.log 2 := by
        unfold Real.logb
        exact div_le_div_of_nonneg_right h7 hl2.le
      have hnpos : (0 : ℝ) < n := by linarith
      rw [div_le_iff₀ hnpos]
      have : (1 / Real.log 2) * (Real.log n / n) * n + (Real.log 19 / Real.log 2 + 14) * (1 / n) * n
          = (Real.log 19 + Real.log n) / Real.log 2 + 14 := by
        field_simp
        ring
      rw [add_mul, this]
      linarith
  have hlim : Tendsto (fun n : ℕ => (1 / Real.log 2) * (Real.log (n : ℝ) / n) +
      (Real.log 19 / Real.log 2 + 14) * (1 / n)) atTop (𝓝 0) := by
    have := (h1.const_mul (1 / Real.log 2)).add (h2.const_mul (Real.log 19 / Real.log 2 + 14))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hb.mono fun n h => h.1) (hb.mono fun n h => h.2)

/-- Kimberling's conjecture: lim a(n)/n = 4. -/
theorem conjecture : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 4) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n : ℕ in atTop, ‖(a n : ℝ) / n - 4‖ ≤
      (Real.logb 2 (16 * n + 3) + 14) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := a_bound hn
    rw [Real.norm_eq_abs, show (a n : ℝ) / n - 4 = (2 * a n - 8 * n) / (2 * n) by
      field_simp; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n),
      div_le_div_iff₀ (by positivity) hnpos]
    have hlpos : 0 ≤ Real.logb 2 (16 * n + 3) := Real.logb_nonneg (by norm_num) (by linarith)
    nlinarith
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb tendsto_log_div

end OMA.S_oeis_a285961

theorem OMA.solution : type_of% @OMA.S_oeis_a285961.main :=
  OMA.S_oeis_a285961.conjecture
