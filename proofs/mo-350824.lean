import OMAStatements.S_mo_350824

namespace MO350824

open OMA.S_mo_350824

/-- The reciprocal normalization (n!/f(n)) as computed by the greedy steps. -/
private def weight (n : ℕ) : ℕ :=
  if n ≤ 3 then n.factorial
  else if n ≤ 13 then 4 * weight (n - 1)
  else 4 * (n / 2).factorial * weight ((n + 1) / 2)
termination_by n
decreasing_by all_goals omega

private theorem weight_small {n : ℕ} (hn : n ≤ 3) : weight n = n.factorial := by
  rw [weight, if_pos hn]

private theorem weight_middle {n : ℕ} (h₁ : 4 ≤ n) (h₂ : n ≤ 13) :
    weight n = 4 * weight (n - 1) := by
  rw [weight, if_neg (by omega), if_pos h₂]

private theorem weight_large {n : ℕ} (hn : 13 < n) :
    weight n = 4 * (n / 2).factorial * weight ((n + 1) / 2) := by
  rw [weight, if_neg (by omega), if_neg (by omega)]

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n ≤ 3
    · rw [weight_small h₁]
      exact Nat.factorial_pos n
    by_cases h₂ : n ≤ 13
    · rw [weight_middle (by omega) h₂]
      exact Nat.mul_pos (by decide) (ih _ (by omega))
    · rw [weight_large (by omega)]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (ih _ (by omega))

private theorem factorial_transfer (s c t : ℕ) (h : s ≤ c) :
    (s + t).factorial * c.factorial ≤ s.factorial * (c + t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.add_succ, Nat.factorial_succ]
    calc
      (s + t + 1) * (s + t).factorial * c.factorial =
          (s + t + 1) * ((s + t).factorial * c.factorial) := by rw [mul_assoc]
      _ ≤ (c + t + 1) * (s.factorial * (c + t).factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = s.factorial * ((c + t + 1) * (c + t).factorial) := by ac_rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
private theorem check_small_maximizers (n a : ℕ) (hn : 4 ≤ n) (h₁ : n < 27)
    (ha : (n + 1) / 2 ≤ a) (ha' : a < n) :
    4 * (n - a).factorial * weight a ≤ weight n := by
  have h2 : weight 2 = 2 := by
    rw [weight_small (by decide)]
    decide
  have h3 : weight 3 = 6 := by
    rw [weight_small (by decide)]
    decide
  have h4 : weight 4 = 24 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h3]
  have h5 : weight 5 = 96 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h4]
  have h6 : weight 6 = 384 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h5]
  have h7 : weight 7 = 1536 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h6]
  have h8 : weight 8 = 6144 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h7]
  have h9 : weight 9 = 24576 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h8]
  have h10 : weight 10 = 98304 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h9]
  have h11 : weight 11 = 393216 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h10]
  have h12 : weight 12 = 1572864 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h11]
  have h13 : weight 13 = 6291456 := by
    rw [weight_middle (by decide) (by decide)]
    norm_num [h12]
  have h14 : weight 14 = 30965760 := by
    rw [weight_large (by decide)]
    norm_num [h7, Nat.factorial]
  have h15 : weight 15 = 123863040 := by
    rw [weight_large (by decide)]
    norm_num [h8, Nat.factorial]
  have h16 : weight 16 = 990904320 := by
    rw [weight_large (by decide)]
    norm_num [h8, Nat.factorial]
  have h17 : weight 17 = 3963617280 := by
    rw [weight_large (by decide)]
    norm_num [h9, Nat.factorial]
  have h18 : weight 18 = 35672555520 := by
    rw [weight_large (by decide)]
    norm_num [h9, Nat.factorial]
  have h19 : weight 19 = 142690222080 := by
    rw [weight_large (by decide)]
    norm_num [h10, Nat.factorial]
  have h20 : weight 20 = 1426902220800 := by
    rw [weight_large (by decide)]
    norm_num [h10, Nat.factorial]
  have h21 : weight 21 = 5707608883200 := by
    rw [weight_large (by decide)]
    norm_num [h11, Nat.factorial]
  have h22 : weight 22 = 62783697715200 := by
    rw [weight_large (by decide)]
    norm_num [h11, Nat.factorial]
  have h23 : weight 23 = 251134790860800 := by
    rw [weight_large (by decide)]
    norm_num [h12, Nat.factorial]
  have h24 : weight 24 = 3013617490329600 := by
    rw [weight_large (by decide)]
    norm_num [h12, Nat.factorial]
  have h25 : weight 25 = 12054469961318400 := by
    rw [weight_large (by decide)]
    norm_num [h13, Nat.factorial]
  have h26 : weight 26 = 156708109497139200 := by
    rw [weight_large (by decide)]
    norm_num [h13, Nat.factorial]
  interval_cases n <;> norm_num at ha <;> interval_cases a <;>
    norm_num [Nat.factorial, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]

private theorem greedy_upper (n : ℕ) : ∀ a, 4 ≤ n → (n + 1) / 2 ≤ a → a < n →
    4 * (n - a).factorial * weight a ≤ weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a hn h₁ h₂
    by_cases hn' : n < 27
    · exact check_small_maximizers n a hn hn' h₁ h₂
    let u := n / 2
    let v := (n + 1) / 2
    let c := a / 2
    let d := (a + 1) / 2
    have hnparts : n = u + v := by dsimp [u, v]; omega
    have haparts : a = c + d := by dsimp [c, d]; omega
    have hcv : c ≤ u := by dsimp [c, u]; omega
    have hdv : d ≤ v := by dsimp [d, v]; omega
    have hvd : (v + 1) / 2 ≤ d := by dsimp [v, d] at *; omega
    have hav : v ≤ a := h₁
    have hvn : v < n := by dsimp [v]; omega
    have hv4 : 4 ≤ v := by dsimp [v]; omega
    have hs : v - d ≤ c := by omega
    have hargs : n - a = (v - d) + (u - c) := by omega
    have hf : (n - a).factorial * c.factorial ≤ (v - d).factorial * u.factorial := by
      rw [hargs]
      simpa only [show c + (u - c) = u by omega] using factorial_transfer (v - d) c (u - c) hs
    rw [weight_large (show 13 < n by omega), weight_large (show 13 < a by omega)]
    change 4 * (n - a).factorial * (4 * c.factorial * weight d) ≤
      4 * u.factorial * weight v
    by_cases he : d = v
    · have hdiff : n - a = 1 := by dsimp [d, v] at he; omega
      have huc : u = c + 1 := by omega
      have hu : 4 ≤ c + 1 := by dsimp [c]; omega
      rw [he, hdiff, huc, Nat.factorial_succ]
      calc
        4 * (1 : ℕ).factorial * (4 * c.factorial * weight v) =
            4 * (4 * c.factorial) * weight v := by simp [mul_assoc]
        _ ≤ 4 * ((c + 1) * c.factorial) * weight v := by gcongr
    · have hgt : d < v := lt_of_le_of_ne hdv he
      have hrec := ih v hvn d hv4 hvd hgt
      calc
        4 * (n - a).factorial * (4 * c.factorial * weight d) =
            4 * (4 * ((n - a).factorial * c.factorial) * weight d) := by ring
        _ ≤ 4 * (4 * ((v - d).factorial * u.factorial) * weight d) := by gcongr
        _ = 4 * u.factorial * (4 * (v - d).factorial * weight d) := by ring
        _ ≤ 4 * u.factorial * weight v := Nat.mul_le_mul_left _ hrec

private theorem greedy_equality (n : ℕ) (hn : 4 ≤ n) :
    ∃ a, (n + 1) / 2 ≤ a ∧ a < n ∧ 4 * (n - a).factorial * weight a = weight n := by
  by_cases h : n ≤ 13
  · refine ⟨n - 1, by omega, by omega, ?_⟩
    rw [weight_middle hn h, show n - (n - 1) = 1 by omega]
    simp
  · refine ⟨(n + 1) / 2, le_rfl, by omega, ?_⟩
    rw [weight_large (n := n) (by omega), show n - (n + 1) / 2 = n / 2 by omega]

end MO350824

namespace MO350824

open OMA.S_mo_350824

private theorem weight_pos_rat (n : ℕ) : (0 : ℚ) < (weight n : ℚ) := by
  exact_mod_cast weight_pos n

private theorem normalize_cost {n a : ℕ} (h : a ≤ n) :
    (1 / 4 : ℚ) * (n.choose a : ℚ) * ((a.factorial : ℚ) / (weight a : ℚ)) =
      (n.factorial : ℚ) / (4 * ((n - a).factorial : ℚ) * (weight a : ℚ)) := by
  have hcast : (n.choose a : ℚ) * (a.factorial : ℚ) * ((n - a).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hW := weight_pos_rat a
  have hA : (0 : ℚ) < ((n - a).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos (n - a)
  apply (eq_div_iff (by positivity)).mpr
  field_simp
  linear_combination hcast

private theorem f_normalized (n : ℕ) : f n = (n.factorial : ℚ) / (weight n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · rw [f, dif_pos hn]
      apply le_antisymm
      · obtain ⟨a, ha, ha', he⟩ := greedy_equality n hn
        let j : { x // x ∈ Finset.Ico ((n + 1) / 2) n } := ⟨a, Finset.mem_Ico.mpr ⟨ha, ha'⟩⟩
        apply (Finset.inf'_le _ (Finset.mem_attach _ j)).trans
        change (1 / 4 : ℚ) * (n.choose a : ℚ) * f a ≤ _
        rw [ih a ha', normalize_cost ha'.le]
        have he' : 4 * ((n - a).factorial : ℚ) * (weight a : ℚ) = (weight n : ℚ) := by
          exact_mod_cast he
        rw [he']
      · apply Finset.le_inf'
        intro j _
        have hj := Finset.mem_Ico.mp j.2
        rw [ih j.1 hj.2, normalize_cost hj.2.le]
        have he' : (4 : ℚ) * ((n - j.1).factorial : ℚ) * (weight j.1 : ℚ) ≤ (weight n : ℚ) := by
          exact_mod_cast greedy_upper n j.1 hn hj.1 hj.2
        have hW := weight_pos_rat j.1
        have hA : (0 : ℚ) < ((n - j.1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos (n - j.1)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) he'
    · rw [f, dif_neg hn, weight_small (by omega)]
      apply (eq_div_iff _).mpr
      · simp
      · exact_mod_cast (Nat.factorial_pos n).ne'

private def ceilPow (n k : ℕ) : ℕ := (n + 2 ^ k - 1) / 2 ^ k

private theorem ceilPow_eq_pred {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ceilPow n k = (n - 1) / 2 ^ k + 1 := by
  unfold ceilPow
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  rw [show n + 2 ^ k - 1 = n - 1 + 2 ^ k by omega]
  rw [Nat.add_div_right _ (by positivity)]

private theorem ceilPow_zero (n : ℕ) : ceilPow n 0 = n := by simp [ceilPow]

private theorem ceilPow_half {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ceilPow n (k + 1) = ceilPow ((n + 1) / 2) k := by
  rw [ceilPow_eq_pred hn, ceilPow_eq_pred (by omega)]
  rw [show (n + 1) / 2 - 1 = (n - 1) / 2 by omega, Nat.div_div_eq_div_mul, pow_succ, mul_comm 2]

private theorem mid_weight (n : ℕ) (hn : 3 ≤ n) (h : n ≤ 13) :
    weight n = 6 * 4 ^ (n - 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n = 3
    · subst n
      rw [weight_small (by decide)]
      decide
    · rw [weight_middle (by omega) h, ih (n - 1) (by omega) (by omega) (by omega),
        show n - 3 = (n - 1 - 3) + 1 by omega, pow_succ]
      ring

private theorem weight_expanded (n : ℕ) (hn : 3 ≤ n) :
    3 ≤ ceilPow n (steps n) ∧
      weight n = 6 * 4 ^ (ceilPow n (steps n) + steps n - 3) *
        ∏ k ∈ Finset.range (steps n), (ceilPow n k / 2).factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 13
    · have hs : steps n = 0 := by rw [steps, dif_pos h]
      rw [hs, ceilPow_zero, Finset.prod_range_zero, mul_one, add_zero]
      exact ⟨hn, mid_weight n hn h⟩
    · let m := (n + 1) / 2
      have hm : 3 ≤ m := by dsimp [m]; omega
      have hm' : m < n := by dsimp [m]; omega
      have hs : steps n = steps m + 1 := by rw [steps, dif_neg h, add_comm]
      have hceil (k : ℕ) : ceilPow n (k + 1) = ceilPow m k := ceilPow_half (by omega) k
      obtain ⟨h₁, h₂⟩ := ih m hm' hm
      rw [hs, hceil]
      refine ⟨h₁, ?_⟩
      rw [Finset.prod_range_succ', ceilPow_zero]
      simp_rw [hceil]
      rw [weight_large (n := n) (by omega)]
      change 4 * (n / 2).factorial * weight m = _
      rw [h₂, show ceilPow m (steps m) + (steps m + 1) - 3 =
        (ceilPow m (steps m) + steps m - 3) + 1 by omega, pow_succ]
      ring

private theorem quotient_mid (n k : ℕ) :
    ceilPow n k / 2 = (n + 2 ^ k - 1) / 2 ^ (k + 1) := by
  rw [ceilPow, Nat.div_div_eq_div_mul, pow_succ]

private theorem result (n : ℕ) (hn : 3 ≤ n) : f n = closedForm n := by
  rw [f_normalized, closedForm]
  have h := (weight_expanded n hn).2
  simp_rw [quotient_mid, ceilPow] at h
  norm_cast
  rw [h]

end MO350824

/--
Normalizing by the factorial turns the minimum into a factorial-weighted
maximum. Splitting the index and the candidate into their lower and upper
halves reduces the maximum bound to the same bound at a smaller index. The
floor-halving product then unfolds to the stated rounded factorials.
-/
theorem OMA.solution : type_of% @OMA.S_mo_350824.main := by
  exact MO350824.result
