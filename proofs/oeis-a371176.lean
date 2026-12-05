import OMAStatements.S_oeis_a371176

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Classical

namespace OMA.S_oeis_a371176_Proof

open OMA.S_oeis_a371176 Filter Topology

/-! ### Part 1: Binary digit sum and 2-adic valuation -/

private lemma digits2_two_mul (k : ℕ) :
    (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * k)]
    simp

private lemma digits2_two_mul_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * k + 1)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]
  simp [add_comm]

private lemma digits2_pow_two_mul (j k : ℕ) :
    (Nat.digits 2 (2 ^ j * k)).sum = (Nat.digits 2 k).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, digits2_two_mul, ih]

private lemma digits2_sum_eq_zero_iff (q : ℕ) :
    (Nat.digits 2 q).sum = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have hne : Nat.digits 2 q ≠ [] := by
      simpa [Nat.digits_eq_nil_iff_eq_zero] using hq
    have hlast_ne : (Nat.digits 2 q).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hq
    have hmem : (Nat.digits 2 q).getLast hne ∈ Nat.digits 2 q := List.getLast_mem hne
    have hzero := (List.sum_eq_zero_iff.mp h) _ hmem
    exact hlast_ne hzero
  · rintro rfl
    simp

private lemma padicValNat_two_pow_mul_odd (j q : ℕ) :
    padicValNat 2 (2 ^ j * (2 * q + 1)) = j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega)]
  rw [padicValNat.prime_pow]
  have hodd : ¬ (2 : ℕ) ∣ 2 * q + 1 := by omega
  rw [padicValNat.eq_zero_of_not_dvd hodd, add_zero]

private lemma P_iff_digits2 (j q : ℕ) :
    P (2 ^ j * (2 * q + 1)) ↔ (Nat.digits 2 q).sum ≤ j := by
  unfold P
  rw [digits2_pow_two_mul, digits2_two_mul_add_one, padicValNat_two_pow_mul_odd]
  have hpos : 1 ≤ 2 ^ j * (2 * q + 1) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith
  simp [hpos]

private lemma P_pow_two (m : ℕ) : P (2 ^ m) := by
  have h := (P_iff_digits2 m 0).mpr (by simp)
  simpa using h

/-! ### Part 2: Exact Fibonacci counting -/

private noncomputable def F (b j : ℕ) : ℕ :=
  ((Finset.range (2 ^ b)).filter (fun q => (Nat.digits 2 q).sum ≤ j)).card

private noncomputable def N (m : ℕ) : ℕ :=
  ((Finset.range (2 ^ m)).filter P).card

private lemma F_zero_left (j : ℕ) : F 0 j = 1 := by
  unfold F
  rw [pow_zero, Finset.range_one, Finset.filter_true_of_mem (by simp)]
  simp

private lemma F_zero_right (b : ℕ) : F b 0 = 1 := by
  unfold F
  have hset : (Finset.range (2 ^ b)).filter (fun q => (Nat.digits 2 q).sum ≤ 0) = {0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.le_zero,
      digits2_sum_eq_zero_iff]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨by positivity, rfl⟩
  rw [hset, Finset.card_singleton]

private lemma F_succ_succ (b j : ℕ) : F (b + 1) (j + 1) = F b (j + 1) + F b j := by
  unfold F
  set S := (Finset.range (2 ^ (b + 1))).filter (fun q => (Nat.digits 2 q).sum ≤ j + 1)
  have hsplit : S.card = (S.filter (fun q => q % 2 = 0)).card +
      (S.filter (fun q => ¬ q % 2 = 0)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S _),
      Finset.filter_union_filter_not_eq]
  rw [hsplit]
  congr 1
  · symm
    refine Finset.card_bij (fun q _ => 2 * q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      simp only [S, Finset.mem_filter, Finset.mem_range, digits2_two_mul]
      refine ⟨⟨?_, hq.2⟩, by omega⟩
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    · intro q₁ _ q₂ _ h; omega
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨x / 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have h2 : 2 * (x / 2) = x := by omega
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      refine ⟨by omega, ?_⟩
      have hsum := digits2_two_mul (x / 2)
      rw [h2] at hsum
      omega
  · symm
    refine Finset.card_bij (fun q _ => 2 * q + 1) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      simp only [S, Finset.mem_filter, Finset.mem_range, digits2_two_mul_add_one]
      refine ⟨⟨?_, by omega⟩, by omega⟩
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    · intro q₁ _ q₂ _ h; omega
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨x / 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have h2 : 2 * (x / 2) + 1 = x := by omega
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      refine ⟨by omega, ?_⟩
      have hsum := digits2_two_mul_add_one (x / 2)
      rw [h2] at hsum
      omega

private lemma N_succ_eq_sum (m : ℕ) :
    N (m + 1) = ∑ j ∈ Finset.range (m + 1), F (m - j) j := by
  unfold N F
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun x _ => 2 ^ x.1 * (2 * x.2 + 1)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
    rcases hx with ⟨hj, hq, hdig⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, (P_iff_digits2 x.1 x.2).mpr hdig⟩
    have hpow : 2 ^ (m + 1) = 2 ^ x.1 * (2 * 2 ^ (m - x.1)) := by
      rw [← mul_assoc, ← pow_succ, ← pow_add]
      congr 1; omega
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro x₁ _ x₂ _ h
    have hj : x₁.1 = x₂.1 := by
      have hv := congrArg (padicValNat 2) h
      rw [padicValNat_two_pow_mul_odd, padicValNat_two_pow_mul_odd] at hv
      exact hv
    have hq : x₁.2 = x₂.2 := by
      rw [hj] at h
      have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ x₂.1) h
      omega
    exact Sigma.ext hj (heq_of_eq hq)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hklt, hPk⟩
    have hkpos : 0 < k := by exact lt_of_lt_of_le Nat.zero_lt_one hPk.1
    set j := padicValNat 2 k
    have hdvd : 2 ^ j ∣ k := pow_padicValNat_dvd
    set t := k / 2 ^ j
    have hk_eq : 2 ^ j * t = k := Nat.mul_div_cancel' hdvd
    have ht_odd : ¬ (2 : ℕ) ∣ t := by
      intro h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hdvd' : 2 ^ (j + 1) ∣ k := by
        rw [← hk_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ j) h2
      have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hkpos)).mp hdvd'
      omega
    have ht_mod : t % 2 = 1 := by
      have hne : t % 2 ≠ 0 := fun h => ht_odd (Nat.dvd_of_mod_eq_zero h)
      omega
    set q := t / 2
    have ht_eq : 2 * q + 1 = t := by omega
    have hk_decomp : 2 ^ j * (2 * q + 1) = k := by rw [ht_eq, hk_eq]
    have hj_lt : j < m + 1 := by
      have h1 : 2 ^ j ≤ k := by
        rw [← hk_decomp]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 2 ^ j < 2 ^ (m + 1) := lt_of_le_of_lt h1 hklt
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hq_lt : q < 2 ^ (m - j) := by
      have hpow : 2 ^ (m + 1) = 2 ^ j * (2 * 2 ^ (m - j)) := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]
        congr 1; omega
      rw [← hk_decomp, hpow] at hklt
      have hlt' := lt_of_mul_lt_mul_left hklt (Nat.zero_le _)
      omega
    have hdig : (Nat.digits 2 q).sum ≤ j := by
      rw [← hk_decomp] at hPk
      exact (P_iff_digits2 j q).mp hPk
    refine ⟨⟨j, q⟩, ?_, hk_decomp⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
    exact ⟨hj_lt, hq_lt, hdig⟩

private lemma sum_F_eq_fib (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (m - j) j = Nat.fib (m + 3) - 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp [F_zero_left]
      rfl
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [F_zero_left, F_zero_right]
      rfl
    | n + 2 =>
      have h1 : ∑ j ∈ Finset.range (n + 3), F (n + 2 - j) j =
          (∑ j ∈ Finset.range (n + 2), F (n + 1 - j) (j + 1)) + F (n + 2) 0 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.reduceSubDiff]
      have h2 : ∑ j ∈ Finset.range (n + 2), F (n + 1 - j) (j + 1) =
          (∑ j ∈ Finset.range (n + 1), F (n + 1 - j) (j + 1)) + F 0 (n + 2) := by
        rw [Finset.sum_range_succ]
        simp
      have h3 : ∑ j ∈ Finset.range (n + 1), F (n + 1 - j) (j + 1) =
          (∑ j ∈ Finset.range (n + 1), F (n - j) (j + 1)) +
          (∑ j ∈ Finset.range (n + 1), F (n - j) j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, F_succ_succ]
      have h4 : ∑ j ∈ Finset.range (n + 2), F (n + 1 - j) j =
          (∑ j ∈ Finset.range (n + 1), F (n - j) (j + 1)) + 1 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, F_zero_right, Nat.reduceSubDiff]
      have ih1 : ∑ j ∈ Finset.range (n + 2), F (n + 1 - j) j = Nat.fib (n + 4) - 1 :=
        ih (n + 1) (by omega)
      have ih0 : ∑ j ∈ Finset.range (n + 1), F (n - j) j = Nat.fib (n + 3) - 1 :=
        ih n (by omega)
      have hfib_rec : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
      have hfib3 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
      have hfib4 : 1 ≤ Nat.fib (n + 4) := Nat.fib_pos.mpr (by omega)
      calc ∑ j ∈ Finset.range (n + 3), F (n + 2 - j) j
          = (∑ j ∈ Finset.range (n + 1), F (n - j) (j + 1)) +
            (∑ j ∈ Finset.range (n + 1), F (n - j) j) + 1 + 1 := by
              rw [h1, h2, h3, F_zero_left, F_zero_right]
        _ = ((∑ j ∈ Finset.range (n + 1), F (n - j) (j + 1)) + 1) +
            (∑ j ∈ Finset.range (n + 1), F (n - j) j) + 1 := by omega
        _ = (∑ j ∈ Finset.range (n + 2), F (n + 1 - j) j) +
            (∑ j ∈ Finset.range (n + 1), F (n - j) j) + 1 := by rw [← h4]
        _ = (Nat.fib (n + 4) - 1) + (Nat.fib (n + 3) - 1) + 1 := by rw [ih1, ih0]
        _ = Nat.fib (n + 5) - 1 := by omega

private lemma N_eq_fib (m : ℕ) : N m = Nat.fib (m + 2) - 1 := by
  cases m with
  | zero =>
    unfold N
    simp [P]
  | succ m =>
    rw [N_succ_eq_sum, sum_F_eq_fib]

/-! ### Part 3: Pinning down `a n` between consecutive powers of 2 -/

private lemma P_infinite : {k : ℕ | P k}.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by norm_num : 1 < 2)) P_pow_two

private lemma count_P_pow_two (m : ℕ) : Nat.count P (2 ^ m) = N m := by
  rw [Nat.count_eq_card_filter_range]
  unfold N
  congr 1

private lemma pow_two_le_nth_of_N_le {m k : ℕ} (h : N m ≤ k) :
    2 ^ m ≤ Nat.nth P k := by
  by_contra hlt
  push Not at hlt
  have hmem : P (Nat.nth P k) := Nat.nth_mem_of_infinite P_infinite k
  have hstep : Nat.count P (Nat.nth P k + 1) = k + 1 := by
    rw [Nat.count_succ, if_pos hmem, Nat.count_nth_of_infinite P_infinite]
  have hmono : Nat.count P (Nat.nth P k + 1) ≤ Nat.count P (2 ^ m) :=
    Nat.count_monotone P (by omega)
  rw [hstep, count_P_pow_two] at hmono
  omega

private lemma nth_lt_pow_two_of_lt_N {m k : ℕ} (h : k < N m) :
    Nat.nth P k < 2 ^ m := by
  by_contra hle
  push Not at hle
  have hmono : Nat.count P (2 ^ m) ≤ Nat.count P (Nat.nth P k) :=
    Nat.count_monotone P hle
  rw [count_P_pow_two, Nat.count_nth_of_infinite P_infinite] at hmono
  omega

private lemma le_fib_add_two (n : ℕ) : n + 1 ≤ Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [Nat.fib_add_two]
      have h1 : k + 2 ≤ Nat.fib (k + 2 + 1) := ih (k + 1) (by omega)
      have h2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
      omega

private lemma exists_bracket (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.fib (m + 2) ≤ n ∧ n ≤ Nat.fib (m + 3) ∧
      2 ^ m ≤ a n ∧ a n ≤ 2 ^ (m + 1) := by
  have hex : ∃ j, n ≤ N j := ⟨n, by rw [N_eq_fib]; have := le_fib_add_two n; omega⟩
  set j := Nat.find hex
  have hj_le : n ≤ N j := Nat.find_spec hex
  have hj_ge2 : 2 ≤ j := by
    by_contra hj
    have hjlt : j = 0 ∨ j = 1 := by omega
    rcases hjlt with h0 | h1
    · rw [h0, N_eq_fib] at hj_le
      have : Nat.fib (0 + 2) = 1 := by decide
      omega
    · rw [h1, N_eq_fib] at hj_le
      have : Nat.fib (1 + 2) = 2 := by decide
      omega
  set m := j - 1
  have hm1 : 1 ≤ m := by omega
  have hmj : m + 1 = j := by omega
  have hlt : N m < n := by
    have hmin := Nat.find_min hex (by omega : m < j)
    omega
  have hle : n ≤ N (m + 1) := by rwa [hmj]
  refine ⟨m, hm1, ?_, ?_, ?_, ?_⟩
  · rw [N_eq_fib] at hlt
    have : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    omega
  · rw [N_eq_fib, show m + 1 + 2 = m + 3 by omega] at hle
    omega
  · unfold a
    exact pow_two_le_nth_of_N_le (by omega)
  · unfold a
    exact le_of_lt (nth_lt_pow_two_of_lt_N (by omega))

/-! ### Part 4: Fibonacci growth bounds and the limit -/

private noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

private lemma one_lt_phi : 1 < φ := by
  unfold φ
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma phi_lt_two : φ < 2 := by
  unfold φ
  have h3 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

private lemma phi_pos : 0 < φ := by linarith [one_lt_phi]

private lemma log_phi_pos : 0 < Real.log φ := Real.log_pos one_lt_phi

private lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma fib_le_phi_pow (k : ℕ) : (Nat.fib k : ℝ) ≤ φ ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp; linarith [one_lt_phi]
    | n + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add]
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hstep : φ ^ (n + 2) = φ ^ n + φ ^ (n + 1) := by
        calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by rw [pow_add]
          _ = φ ^ n * (φ + 1) := by rw [phi_sq]
          _ = φ ^ n + φ ^ (n + 1) := by ring
      linarith

private lemma phi_pow_div_three_le_fib (k : ℕ) (hk : 1 ≤ k) :
    φ ^ k / 3 ≤ (Nat.fib k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 =>
      simp only [pow_one, Nat.fib_one, Nat.cast_one]
      linarith [phi_lt_two]
    | 2 =>
      simp only [Nat.fib_two, Nat.cast_one]
      rw [phi_sq]
      linarith [phi_lt_two]
    | n + 3 =>
      rw [Nat.fib_add_two, Nat.cast_add]
      have h1 := ih (n + 1) (by omega) (by omega)
      have h2 := ih (n + 2) (by omega) (by omega)
      have hstep : φ ^ (n + 3) = φ ^ (n + 1) + φ ^ (n + 2) := by
        calc φ ^ (n + 3) = φ ^ (n + 1) * φ ^ 2 := by ring
          _ = φ ^ (n + 1) * (φ + 1) := by rw [phi_sq]
          _ = φ ^ (n + 1) + φ ^ (n + 2) := by ring
      linarith

private lemma tendsto_linear_ratio (c₁ c₂ : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + c₁) * Real.log 2 / ((k : ℝ) * Real.log φ + c₂))
      atTop (nhds (Real.log 2 / Real.log φ)) := by
  have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun k : ℕ => (1 + c₁ * ((1 : ℝ) / (k : ℝ))) * Real.log 2)
      atTop (nhds (Real.log 2)) := by
    have := ((h0.const_mul c₁).const_add 1).mul_const (Real.log 2)
    simpa using this
  have hden : Tendsto (fun k : ℕ => Real.log φ + c₂ * ((1 : ℝ) / (k : ℝ)))
      atTop (nhds (Real.log φ)) := by
    have := (h0.const_mul c₂).const_add (Real.log φ)
    simpa using this
  have hdiv := hnum.div hden (ne_of_gt log_phi_pos)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  field_simp [hk_ne]

private lemma main_tendsto :
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ))
      atTop (nhds (Real.log 2 / Real.log φ)) := by
  let m : ℕ → ℕ := fun n =>
    if h : 2 ≤ n then (exists_bracket n h).choose else 0
  have hm_spec : ∀ n, 2 ≤ n →
      1 ≤ m n ∧ Nat.fib (m n + 2) ≤ n ∧ n ≤ Nat.fib (m n + 3) ∧
      2 ^ m n ≤ a n ∧ a n ≤ 2 ^ (m n + 1) := by
    intro n hn
    have hdef : m n = (exists_bracket n hn).choose := dif_pos hn
    rw [hdef]
    exact (exists_bracket n hn).choose_spec
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max 2 (Nat.fib (M + 3) + 1), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hle := (hm_spec n hn2).2.2.1
    by_contra hlt
    push Not at hlt
    have hfib_le : Nat.fib (m n + 3) ≤ Nat.fib (M + 3) :=
      Nat.fib_mono (by omega)
    have hn_gt : Nat.fib (M + 3) + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have h_lower_lim : Tendsto (fun n : ℕ =>
      ((m n : ℝ) + 0) * Real.log 2 / ((m n : ℝ) * Real.log φ + 3 * Real.log φ))
      atTop (nhds (Real.log 2 / Real.log φ)) :=
    (tendsto_linear_ratio 0 (3 * Real.log φ)).comp hm_tendsto
  have h_upper_lim : Tendsto (fun n : ℕ =>
      ((m n : ℝ) + 1) * Real.log 2 / ((m n : ℝ) * Real.log φ + (-Real.log 3)))
      atTop (nhds (Real.log 2 / Real.log φ)) :=
    (tendsto_linear_ratio 1 (-Real.log 3)).comp hm_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim h_upper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rcases hm_spec n hn with ⟨hm1, _, hn_le_fib, hpow_le, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_an_ge : (m n : ℝ) * Real.log 2 ≤ Real.log (a n : ℝ) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m n := by positivity
      have hcast : ((2 : ℝ) ^ m n) ≤ (a n : ℝ) := by exact_mod_cast hpow_le
      calc (m n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m n) := by rw [Real.log_pow]
        _ ≤ Real.log (a n : ℝ) := Real.log_le_log h2pos hcast
    have hlog_n_le : Real.log (n : ℝ) ≤ (m n : ℝ) * Real.log φ + 3 * Real.log φ := by
      have hcast : (n : ℝ) ≤ φ ^ (m n + 3) :=
        le_trans (by exact_mod_cast hn_le_fib) (fib_le_phi_pow (m n + 3))
      calc Real.log (n : ℝ) ≤ Real.log (φ ^ (m n + 3)) := Real.log_le_log hn_pos hcast
        _ = ((m n + 3 : ℕ) : ℝ) * Real.log φ := Real.log_pow φ (m n + 3)
        _ = (m n : ℝ) * Real.log φ + 3 * Real.log φ := by push_cast; ring
    rw [add_zero]
    calc (m n : ℝ) * Real.log 2 / ((m n : ℝ) * Real.log φ + 3 * Real.log φ)
        ≤ (m n : ℝ) * Real.log 2 / Real.log (n : ℝ) := by
          exact div_le_div_of_nonneg_left
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
            hlog_n_pos hlog_n_le
      _ ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) := by
          exact div_le_div_of_nonneg_right hlog_an_ge (le_of_lt hlog_n_pos)
  · have h_ev_den : ∀ᶠ n in atTop, 0 < (m n : ℝ) * Real.log φ + (-Real.log 3) := by
      have hlim : Tendsto (fun n : ℕ => (m n : ℝ) * Real.log φ + (-Real.log 3)) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp hm_tendsto).atTop_mul_const log_phi_pos).atTop_add
          tendsto_const_nhds
      exact hlim.eventually (eventually_gt_atTop 0)
    filter_upwards [eventually_ge_atTop 2, h_ev_den] with n hn hden_pos
    rcases hm_spec n hn with ⟨hm1, hfib_le_n, _, hpow_le, hle_pow⟩
    have han_pos : (0 : ℝ) < (a n : ℝ) := by
      have : 1 ≤ a n := le_trans (Nat.one_le_two_pow) hpow_le
      exact_mod_cast (by omega : 0 < a n)
    have hlog_an_le : Real.log (a n : ℝ) ≤ ((m n : ℝ) + 1) * Real.log 2 := by
      have hcast : (a n : ℝ) ≤ (2 : ℝ) ^ (m n + 1) := by exact_mod_cast hle_pow
      calc Real.log (a n : ℝ) ≤ Real.log ((2 : ℝ) ^ (m n + 1)) := Real.log_le_log han_pos hcast
        _ = ((m n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m n + 1)
        _ = ((m n : ℝ) + 1) * Real.log 2 := by push_cast; ring
    have hlog_n_ge : (m n : ℝ) * Real.log φ + (-Real.log 3) ≤ Real.log (n : ℝ) := by
      have hphi_pow_le : φ ^ m n ≤ φ ^ (m n + 2) := by
        have h1 : (1 : ℝ) ≤ φ ^ 2 := by
          have := one_lt_phi
          nlinarith
        calc φ ^ m n = φ ^ m n * 1 := (mul_one _).symm
          _ ≤ φ ^ m n * φ ^ 2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt phi_pos) _)
          _ = φ ^ (m n + 2) := (pow_add φ (m n) 2).symm
      have hcast : φ ^ m n / 3 ≤ (n : ℝ) :=
        calc φ ^ m n / 3 ≤ φ ^ (m n + 2) / 3 := by linarith
          _ ≤ (Nat.fib (m n + 2) : ℝ) := phi_pow_div_three_le_fib (m n + 2) (by omega)
          _ ≤ (n : ℝ) := by exact_mod_cast hfib_le_n
      have hpos_lhs : 0 < φ ^ m n / 3 := by have := phi_pos; positivity
      calc (m n : ℝ) * Real.log φ + (-Real.log 3)
          = Real.log (φ ^ m n) - Real.log 3 := by rw [Real.log_pow]; ring
        _ = Real.log (φ ^ m n / 3) := by
            rw [Real.log_div (ne_of_gt (pow_pos phi_pos _)) (by norm_num)]
        _ ≤ Real.log (n : ℝ) := Real.log_le_log hpos_lhs hcast
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hden_pos hlog_n_ge
    calc Real.log (a n : ℝ) / Real.log (n : ℝ)
        ≤ ((m n : ℝ) + 1) * Real.log 2 / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_an_le (le_of_lt hlog_n_pos)
      _ ≤ ((m n : ℝ) + 1) * Real.log 2 / ((m n : ℝ) * Real.log φ + (-Real.log 3)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
            hden_pos hlog_n_ge

end OMA.S_oeis_a371176_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a371176.main :=
  OMA.S_oeis_a371176_Proof.main_tendsto.limsup_eq
