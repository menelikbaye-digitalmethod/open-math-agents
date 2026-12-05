import OMAStatements.S_oeis_a319317

namespace A319317

open Finset

/-! ### Digit sums and their generating function -/

/-- Sum of the base `b` digits of `k`. -/
def ds (b k : ℕ) : ℕ := (Nat.digits b k).sum

theorem ds_step (b k : ℕ) (hb : 1 < b) : ds b k = k % b + ds b (k / b) := by
  unfold ds
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  · rw [Nat.digits_def' hb h, List.sum_cons]

theorem ds_mul_add (b q r : ℕ) (hb : 1 < b) (hr : r < b) : ds b (b * q + r) = r + ds b q := by
  rw [ds_step b (b * q + r) hb]
  have h1 : (b * q + r) % b = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h2 : (b * q + r) / b = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  rw [h1, h2]

theorem sum_range_mul (F : ℕ → ℝ) (b M : ℕ) :
    ∑ k ∈ range (b * M), F k = ∑ q ∈ range M, ∑ r ∈ range b, F (b * q + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem gen (b : ℕ) (hb : 1 < b) (x : ℝ) (m : ℕ) :
    ∑ k ∈ range (b ^ m), x ^ ds b k = (∑ r ∈ range b, x ^ r) ^ m := by
  induction m with
  | zero => simp [ds]
  | succ m ih =>
    have e : b ^ (m + 1) = b * b ^ m := pow_succ' b m
    rw [e, sum_range_mul, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [ds_mul_add b q r hb (mem_range.mp hr), pow_add, mul_comm]

theorem gen2 (x : ℝ) (m : ℕ) : ∑ k ∈ range (2 ^ m), x ^ ds 2 k = (1 + x) ^ m := by
  rw [gen 2 (by norm_num) x m]
  congr 1
  simp [sum_range_succ]

theorem gen3 (x : ℝ) (m : ℕ) : ∑ k ∈ range (3 ^ m), x ^ ds 3 k = (1 + x + x ^ 2) ^ m := by
  rw [gen 3 (by norm_num) x m]
  congr 1
  simp [sum_range_succ]

/-! ### The two exponents in terms of digit sums (Legendre) -/

theorem e3_eq (k : ℕ) : OMA.S_oeis_a319317.e3 k = padicValNat 3 (Nat.factorial k) := by
  unfold OMA.S_oeis_a319317.e3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (padicValNat_def (Nat.factorial_ne_zero k)).symm

theorem e4_eq (k : ℕ) : OMA.S_oeis_a319317.e4 k = padicValNat 2 (Nat.factorial k) / 2 := by
  unfold OMA.S_oeis_a319317.e4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne := Nat.factorial_ne_zero k
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [h4, ← pow_mul, padicValNat_dvd_iff_le hne]
    omega
  · rw [h4, ← pow_mul, padicValNat_dvd_iff_le hne]
    omega

theorem good_of_digits (k : ℕ) (h : ds 2 k + 2 ≤ ds 3 k) :
    OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k := by
  rw [e3_eq, e4_eq]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : 1 * padicValNat 2 (Nat.factorial k) = k - (Nat.digits 2 k).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) k
  have h3 : 2 * padicValNat 3 (Nat.factorial k) = k - (Nat.digits 3 k).sum :=
    sub_one_mul_padicValNat_factorial (p := 3) k
  have l2 : (Nat.digits 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  have l3 : (Nat.digits 3 k).sum ≤ k := Nat.digit_sum_le 3 k
  unfold ds at h
  omega

/-! ### Counting the exceptional integers -/

/-- The exceptional set: the digit sum in base 3 does not exceed the one in base 2 by 2. -/
def bad (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun k => ds 3 k < ds 2 k + 2)

theorem card_bad_le (N : ℕ) :
    ((bad N).card : ℝ)
      ≤ (9 / 8) * ∑ k ∈ range (N + 1), (9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k := by
  unfold bad
  rw [card_filter]
  push_cast
  rw [mul_sum]
  have hsub : Icc 1 N ⊆ range (N + 1) := by
    intro k hk
    rw [mem_Icc] at hk
    rw [mem_range]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · apply sum_le_sum
    intro k _
    split_ifs with h
    · have h1 : (9 / 8 : ℝ) ^ ds 3 k ≤ (9 / 8 : ℝ) ^ (ds 2 k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (8 / 9 : ℝ) ^ ds 3 k = ((9 / 8 : ℝ) ^ ds 3 k)⁻¹ := by
        rw [← inv_pow]
        norm_num
      have hpos : 0 < (9 / 8 : ℝ) ^ ds 3 k := by positivity
      have h3 : (9 / 8 : ℝ) * ((9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k)
          = (9 / 8 : ℝ) ^ (ds 2 k + 1) / (9 / 8 : ℝ) ^ ds 3 k := by
        rw [h2, pow_succ]
        field_simp
      rw [h3, le_div_iff₀ hpos, one_mul]
      exact h1
    · positivity
  · intro k _ _
    positivity

theorem cs_bound (N m m' : ℕ) (h2 : N + 1 ≤ 2 ^ m) (h3 : N + 1 ≤ 3 ^ m') :
    (∑ k ∈ range (N + 1), (9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k) ^ 2
      ≤ (145 / 64 : ℝ) ^ m * (15841 / 6561 : ℝ) ^ m' := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range (N + 1)) (fun k => (9 / 8 : ℝ) ^ ds 2 k)
    (fun k => (8 / 9 : ℝ) ^ ds 3 k)
  refine le_trans hcs ?_
  have e2 : ∀ k : ℕ, ((9 / 8 : ℝ) ^ ds 2 k) ^ 2 = (81 / 64 : ℝ) ^ ds 2 k := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e3 : ∀ k : ℕ, ((8 / 9 : ℝ) ^ ds 3 k) ^ 2 = (64 / 81 : ℝ) ^ ds 3 k := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e2, e3]
  have g2 : ∑ k ∈ range (N + 1), (81 / 64 : ℝ) ^ ds 2 k ≤ (145 / 64 : ℝ) ^ m := by
    have h := gen2 (81 / 64) m
    rw [show (1 + 81 / 64 : ℝ) = 145 / 64 by norm_num] at h
    rw [← h]
    apply sum_le_sum_of_subset_of_nonneg (range_mono h2)
    intro k _ _
    positivity
  have g3 : ∑ k ∈ range (N + 1), (64 / 81 : ℝ) ^ ds 3 k ≤ (15841 / 6561 : ℝ) ^ m' := by
    have h := gen3 (64 / 81) m'
    rw [show (1 + 64 / 81 + (64 / 81) ^ 2 : ℝ) = 15841 / 6561 by norm_num] at h
    rw [← h]
    apply sum_le_sum_of_subset_of_nonneg (range_mono h3)
    intro k _ _
    positivity
  apply mul_le_mul g2 g3
  · apply sum_nonneg
    intro k _
    positivity
  · positivity

theorem bad_ratio_sq (N : ℕ) (hN : 1 ≤ N) :
    (((bad N).card : ℝ) / N) ^ 2
      ≤ (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
        * ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ (Nat.log 2 N / 8) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3, L3 = Nat.log 3 N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = L / 8 := ⟨_, rfl⟩
  have a1 : N < 2 ^ (L + 1) := by
    rw [hL]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have a2 : 2 ^ L ≤ N := by
    rw [hL]
    exact Nat.pow_log_le_self 2 hN0
  have b1 : N < 3 ^ (L3 + 1) := by
    rw [hL3]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have b2 : 3 ^ L3 ≤ N := by
    rw [hL3]
    exact Nat.pow_log_le_self 3 hN0
  have hq8 : 8 * q ≤ L := by omega
  have hq8' : L + 1 ≤ 8 + 8 * q := by omega
  have hq5 : 5 * q ≤ L3 + 1 := by
    by_contra hcon
    have h1 : 3 ^ (L3 + 1) ≤ 3 ^ (5 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (3 : ℕ) ^ (5 * q) ≤ 2 ^ (8 * q) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) q
    have h3 : 2 ^ (8 * q) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hq8
    exact absurd (lt_of_lt_of_le b1 (le_trans h1 (le_trans h2 (le_trans h3 a2)))) (lt_irrefl _)
  rw [← hL, ← hq]
  have c1 := card_bad_le N
  have c2 := cs_bound N (L + 1) (L3 + 1) (Nat.succ_le_of_lt a1) (Nat.succ_le_of_lt b1)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ range (N + 1), (9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k :=
    ⟨_, rfl⟩
  rw [← hS] at c1 c2
  have hcard : ((bad N).card : ℝ) ^ 2
      ≤ 81 / 64 * ((145 / 64 : ℝ) ^ (L + 1) * (15841 / 6561 : ℝ) ^ (L3 + 1)) := by
    have h0 : (0 : ℝ) ≤ (bad N).card := Nat.cast_nonneg _
    calc ((bad N).card : ℝ) ^ 2 ≤ (9 / 8 * S) ^ 2 := pow_le_pow_left₀ h0 c1 2
      _ = 81 / 64 * S ^ 2 := by ring
      _ ≤ 81 / 64 * ((145 / 64 : ℝ) ^ (L + 1) * (15841 / 6561 : ℝ) ^ (L3 + 1)) :=
          mul_le_mul_of_nonneg_left c2 (by norm_num)
  have t2 : (145 / 64 : ℝ) ^ (L + 1) ≤ (145 / 128 : ℝ) ^ (L + 1) * (2 * N) := by
    have e : (145 / 64 : ℝ) ^ (L + 1) = (145 / 128 : ℝ) ^ (L + 1) * 2 ^ (L + 1) := by
      rw [← mul_pow]
      norm_num
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : ((2 ^ L : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast a2
    push_cast at h
    rw [pow_succ]
    linarith
  have t3 : (15841 / 6561 : ℝ) ^ (L3 + 1) ≤ (15841 / 19683 : ℝ) ^ (L3 + 1) * (3 * N) := by
    have e : (15841 / 6561 : ℝ) ^ (L3 + 1) = (15841 / 19683 : ℝ) ^ (L3 + 1) * 3 ^ (L3 + 1) := by
      rw [← mul_pow]
      norm_num
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : ((3 ^ L3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast b2
    push_cast at h
    rw [pow_succ]
    linarith
  have u2 : (145 / 128 : ℝ) ^ (L + 1) ≤ (145 / 128 : ℝ) ^ 8 * ((145 / 128 : ℝ) ^ 8) ^ q := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hq8'
  have u3 : (15841 / 19683 : ℝ) ^ (L3 + 1) ≤ ((15841 / 19683 : ℝ) ^ 5) ^ q := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hq5
  have hfin : ((bad N).card : ℝ) ^ 2
      ≤ (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
        * ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ q * (N : ℝ) ^ 2 := by
    calc ((bad N).card : ℝ) ^ 2
        ≤ 81 / 64 * ((145 / 64 : ℝ) ^ (L + 1) * (15841 / 6561 : ℝ) ^ (L3 + 1)) := hcard
      _ ≤ 81 / 64 * (((145 / 128 : ℝ) ^ (L + 1) * (2 * N))
            * ((15841 / 19683 : ℝ) ^ (L3 + 1) * (3 * N))) := by gcongr
      _ ≤ 81 / 64 * ((((145 / 128 : ℝ) ^ 8 * ((145 / 128 : ℝ) ^ 8) ^ q) * (2 * N))
            * (((15841 / 19683 : ℝ) ^ 5) ^ q * (3 * N))) := by gcongr
      _ = (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
            * ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ q * (N : ℝ) ^ 2 := by
          rw [mul_pow]
          ring
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact hfin

theorem log_div_tendsto :
    Filter.Tendsto (fun N : ℕ => Nat.log 2 N / 8) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨2 ^ (8 * M), fun N hN => ?_⟩
  have h1 : Nat.log 2 (2 ^ (8 * M)) ≤ Nat.log 2 N := Nat.log_mono_right hN
  rw [Nat.log_pow (by norm_num)] at h1
  omega

theorem bad_ratio_tendsto :
    Filter.Tendsto (fun N : ℕ => ((bad N).card : ℝ) / N) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h2 := (h1.comp log_div_tendsto).const_mul (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
  rw [mul_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
  · exact Filter.Eventually.of_forall (fun N => by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact Real.le_sqrt_of_sq_le (bad_ratio_sq N hN)

end A319317

theorem OMA.solution : type_of% @OMA.S_oeis_a319317.main := by
  have hsub : ∀ N : ℕ, (Finset.Icc 1 N).filter
      (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k) ⊆ A319317.bad N := by
    intro N k hk
    rw [Finset.mem_filter] at hk
    unfold A319317.bad
    rw [Finset.mem_filter]
    refine ⟨hk.1, ?_⟩
    by_contra hcon
    exact hk.2 (A319317.good_of_digits k (by omega))
  have hG : Filter.Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      A319317.bad_ratio_tendsto
    · intro N
      positivity
    · intro N
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      exact Nat.cast_le.mpr (Finset.card_le_card (hsub N))
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - (((Finset.Icc 1 N).filter
        (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hG
      rw [sub_zero] at h
      exact h
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (fun k => OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)
    rw [Nat.card_Icc] at hc
    have hc' : (((Finset.Icc 1 N).filter
        (fun k => OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card : ℝ)
        + (((Finset.Icc 1 N).filter
        (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card : ℝ) = N := by
      have h : ((Finset.Icc 1 N).filter
          (fun k => OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card
          + ((Finset.Icc 1 N).filter
          (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card = N := by
        omega
      exact_mod_cast h
    rw [eq_div_iff hNpos.ne', sub_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
    · intro N
      positivity
    · intro N
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have h : ((Finset.Icc 1 N).filter
          (fun k => OMA.S_oeis_a319317.e4 k < OMA.S_oeis_a319317.e3 k)).card
          ≤ ((Finset.Icc 1 N).filter
          (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, by omega⟩
      exact Nat.cast_le.mpr h
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
    · intro N
      positivity
    · intro N
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have h : ((Finset.Icc 1 N).filter
          (fun k => OMA.S_oeis_a319317.e4 k = OMA.S_oeis_a319317.e3 k)).card
          ≤ ((Finset.Icc 1 N).filter
          (fun k => ¬ OMA.S_oeis_a319317.e3 k < OMA.S_oeis_a319317.e4 k)).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, by omega⟩
      exact Nat.cast_le.mpr h
