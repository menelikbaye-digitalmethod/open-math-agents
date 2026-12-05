import OMAStatements.S_oeis_a268136

open scoped BigOperators

namespace OMA.A268136Proof

open OMA.S_oeis_a268136

/-! ### Part 1: Every `a245769 n` is an odd integer -/

private lemma catalan_dvd_central (m : ℕ) : (m + 1) ∣ Nat.choose (2 * m) m := by
  exact Nat.succ_dvd_centralBinom m

private lemma a245769_term_even {n j : ℕ} (hj : 1 ≤ j) :
    ∃ t : ℤ,
      (Nat.choose n j : ℚ) * (Nat.choose (n + j) j : ℚ) / (2 * (j : ℚ) - 1) = (2 * t : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  -- j = 1 + m = m + 1
  rcases catalan_dvd_central m with ⟨c, hc⟩
  -- Show C(n, m+1) * C(n+m+1, m+1) = (2*m + 1) * (2 * C(n+m+1, 2*m+2) * c)
  have hnat : Nat.choose n (m + 1) * Nat.choose (n + (m + 1)) (m + 1) =
      (2 * m + 1) * (2 * Nat.choose (n + m + 1) (2 * m + 2) * c) := by
    have hcb := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, hc] at hcb
    have hc' : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * c := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 1 by omega)
      linear_combination hcb
    have h := Nat.choose_mul (n := n + (m + 1)) (k := 2 * (m + 1))
      (s := m + 1) (by omega)
    rw [hc', Nat.add_sub_cancel, show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h
    rw [show n + (m + 1) = n + m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega] at h
    simpa only [Nat.add_assoc, mul_assoc, mul_left_comm, mul_comm] using h.symm
  refine ⟨(Nat.choose (n + m + 1) (2 * m + 2) * c : ℤ), ?_⟩
  rw [show 1 + m = m + 1 by omega]
  have hne : (2 * ((m + 1 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
  rw [div_eq_iff hne]
  have hq : ((Nat.choose n (m + 1) : ℚ) * (Nat.choose (n + (m + 1)) (m + 1) : ℚ)) =
      (2 * (m : ℚ) + 1) * (2 * (Nat.choose (n + m + 1) (2 * m + 2) : ℚ) * (c : ℚ)) := by
    exact_mod_cast hnat
  rw [hq]; push_cast; ring

private lemma a245769_is_odd_int (n : ℕ) : ∃ z : ℤ, Odd z ∧ a245769 n = (z : ℚ) := by
  unfold a245769
  rw [Finset.sum_range_succ']
  have h0 : (Nat.choose n 0 : ℚ) * (Nat.choose (n + 0) 0 : ℚ) / (2 * ((0 : ℕ) : ℚ) - 1) = -1 := by
    simp
  rw [h0]
  have heven : ∀ j : ℕ, ∃ t : ℤ,
      (Nat.choose n (j + 1) : ℚ) * (Nat.choose (n + (j + 1)) (j + 1) : ℚ) / (2 * ((j + 1 : ℕ) : ℚ) - 1) =
        (2 * t : ℚ) := fun j => a245769_term_even (by omega)
  choose t ht using heven
  refine ⟨2 * (∑ j ∈ Finset.range n, t j) - 1, ⟨(∑ j ∈ Finset.range n, t j) - 1, by ring⟩, ?_⟩
  have hsum : ∑ j ∈ Finset.range n,
      (Nat.choose n (j + 1) : ℚ) * (Nat.choose (n + (j + 1)) (j + 1) : ℚ) / (2 * ((j + 1 : ℕ) : ℚ) - 1) =
      ∑ j ∈ Finset.range n, (2 * (t j : ℚ)) :=
    Finset.sum_congr rfl (fun j _ => by simpa using ht j)
  rw [hsum, ← Finset.mul_sum]
  push_cast; ring

/-! ### Part 2: Four-term recurrence for `a245769` via Zeilberger certificate -/

private def descPoch (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => descPoch x r * (x - r)

private lemma descPoch_shift (x : ℚ) (r : ℕ) :
    descPoch (x + 1) r * (x + 1 - r) = (x + 1) * descPoch x r := by
  induction r with
  | zero => simp [descPoch]
  | succ k ih =>
    simp only [descPoch, Nat.cast_add, Nat.cast_one]
    have h1 : x + 1 - (k : ℚ) = x + 1 - (k : ℚ) := rfl
    linear_combination (x - (k : ℚ)) * ih

private lemma choose_mul_fact_eq_descPoch (m r : ℕ) :
    (Nat.choose m r : ℚ) * (r.factorial : ℚ) = descPoch (m : ℚ) r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp [descPoch]
    | succ k =>
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
      have h0 : descPoch 0 (k + 1) = 0 := by
        induction k with
        | zero => simp [descPoch]
        | succ t iht =>
          change descPoch 0 (t + 1) * (0 - ((t + 1 : ℕ) : ℚ)) = 0
          rw [iht, zero_mul]
      exact h0.symm
  | succ n ih =>
    cases r with
    | zero => simp [descPoch]
    | succ k =>
      rw [Nat.choose_succ_succ]
      push_cast
      have h1 := ih (k + 1)
      have h2 := ih k
      have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hdp1 : descPoch ((n : ℚ) + 1) (k + 1) = descPoch ((n : ℚ) + 1) k * ((n : ℚ) + 1 - k) := rfl
      have hdp2 := descPoch_shift (n : ℚ) k
      have hdp3 : descPoch (n : ℚ) (k + 1) = descPoch (n : ℚ) k * ((n : ℚ) - k) := rfl
      rw [hdp1, hdp2, hfac]
      rw [hfac] at h1
      linear_combination h1 + ((k : ℚ) + 1) * h2 + hdp3

private lemma choose_eq_descPoch (m r : ℕ) :
    (Nat.choose m r : ℚ) = descPoch (m : ℚ) r / (r.factorial : ℚ) := by
  have hne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [eq_div_iff hne]
  exact choose_mul_fact_eq_descPoch m r

private lemma choose_succ_left_rat (m r : ℕ) :
    ((m : ℚ) + 1) * (Nat.choose m r : ℚ) = ((m : ℚ) + 1 - r) * (Nat.choose (m + 1) r : ℚ) := by
  rw [choose_eq_descPoch, choose_eq_descPoch]
  have hne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  push_cast
  field_simp [hne]
  linarith [descPoch_shift (m : ℚ) r]

private lemma choose_succ_both_rat (m r : ℕ) :
    ((r : ℚ) + 1) * (Nat.choose (m + 1) (r + 1) : ℚ) = ((m : ℚ) + 1) * (Nat.choose m r : ℚ) := by
  have h := Nat.add_one_mul_choose_eq m r
  have hq : ((m + 1 : ℕ) : ℚ) * (Nat.choose m r : ℚ) =
      (Nat.choose (m + 1) (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

private def Fterm (n k : ℕ) : ℚ :=
  (Nat.choose n k : ℚ) * (Nat.choose (n + k) k : ℚ) / (2 * (k : ℚ) - 1)

private def Gterm (n k : ℕ) : ℚ :=
  if k = 0 then 0
  else 4 * (Nat.choose (n + 2) (k - 1) : ℚ) * (Nat.choose (n + k) (k - 1) : ℚ)

private lemma zeilberger_step (n k : ℕ) :
    ((n : ℚ) + 1) * Fterm n k - (7 * (n : ℚ) + 15) * Fterm (n + 1) k +
      (7 * (n : ℚ) + 13) * Fterm (n + 2) k - ((n : ℚ) + 3) * Fterm (n + 3) k =
    Gterm n (k + 1) - Gterm n k := by
  cases k with
  | zero =>
    simp only [Fterm, Gterm, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, add_zero,
      mul_zero, zero_sub, mul_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    ring
  | succ j =>
    simp only [Fterm, Gterm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    -- Relate all C(n+a, j+1) to A = C(n+3, j+1), and all C(n+a+j+1, j+1) to B = C(n+j+1, j)!
    set A : ℚ := (Nat.choose (n + 3) (j + 1) : ℚ)
    set B : ℚ := (Nat.choose (n + j + 1) j : ℚ)
    have hA1 : ((n : ℚ) + 3) * (Nat.choose (n + 2) (j + 1) : ℚ) = ((n : ℚ) + 2 - j) * A := by
      have h := choose_succ_left_rat (n + 2) (j + 1)
      push_cast at h; linarith
    have hA2 : ((n : ℚ) + 2) * (Nat.choose (n + 1) (j + 1) : ℚ) =
        ((n : ℚ) + 1 - j) * (Nat.choose (n + 2) (j + 1) : ℚ) := by
      have h := choose_succ_left_rat (n + 1) (j + 1)
      push_cast at h; linarith
    have hA3 : ((n : ℚ) + 1) * (Nat.choose n (j + 1) : ℚ) =
        ((n : ℚ) - j) * (Nat.choose (n + 1) (j + 1) : ℚ) := by
      have h := choose_succ_left_rat n (j + 1)
      push_cast at h; linarith
    have hA0 : ((n : ℚ) + 3) * (Nat.choose (n + 2) j : ℚ) = ((j : ℚ) + 1) * A := by
      have h := choose_succ_both_rat (n + 2) j
      push_cast at h; linarith
    -- Second family: C(n + j + 1 + a, j + 1) in terms of B = C(n + j + 1, j)
    have hB0 : ((j : ℚ) + 1) * (Nat.choose (n + (j + 1)) (j + 1) : ℚ) = ((n : ℚ) + 1) * B := by
      have h := Nat.choose_succ_right_eq (n + j + 1) j
      rw [show n + j + 1 - j = n + 1 by omega] at h
      rw [show n + (j + 1) = n + j + 1 by omega]
      have hq : (Nat.choose (n + j + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
          (Nat.choose (n + j + 1) j : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq; linarith
    have hB1 : ((j : ℚ) + 1) * (Nat.choose (n + 1 + (j + 1)) (j + 1) : ℚ) = ((n : ℚ) + j + 2) * B := by
      have h := choose_succ_both_rat (n + j + 1) j
      rw [show n + 1 + (j + 1) = n + j + 1 + 1 by omega]
      push_cast at h; linarith
    have hB2 : ((n : ℚ) + 2) * (Nat.choose (n + 2 + (j + 1)) (j + 1) : ℚ) =
        ((n : ℚ) + j + 3) * (Nat.choose (n + 1 + (j + 1)) (j + 1) : ℚ) := by
      have h := choose_succ_left_rat (n + 1 + (j + 1)) (j + 1)
      rw [show n + 2 + (j + 1) = n + 1 + (j + 1) + 1 by omega]
      push_cast at h; linarith
    have hB3 : ((n : ℚ) + 3) * (Nat.choose (n + 3 + (j + 1)) (j + 1) : ℚ) =
        ((n : ℚ) + j + 4) * (Nat.choose (n + 2 + (j + 1)) (j + 1) : ℚ) := by
      have h := choose_succ_left_rat (n + 2 + (j + 1)) (j + 1)
      rw [show n + 3 + (j + 1) = n + 2 + (j + 1) + 1 by omega]
      push_cast at h; linarith
    -- Express every single binomial coefficient explicitly via A and B!
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
    have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have h2j : 2 * ((j : ℚ) + 1) - 1 ≠ 0 := by linarith
    have eA2 : (Nat.choose (n + 2) (j + 1) : ℚ) = ((n : ℚ) + 2 - j) / ((n : ℚ) + 3) * A := by
      field_simp [hn3]; linarith [hA1]
    have eA1 : (Nat.choose (n + 1) (j + 1) : ℚ) =
        ((n : ℚ) + 1 - j) * ((n : ℚ) + 2 - j) / (((n : ℚ) + 2) * ((n : ℚ) + 3)) * A := by
      rw [eA2] at hA2; field_simp [hn2, hn3] at hA2 ⊢; linarith
    have eA0 : (Nat.choose n (j + 1) : ℚ) =
        ((n : ℚ) - j) * ((n : ℚ) + 1 - j) * ((n : ℚ) + 2 - j) /
          (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3)) * A := by
      rw [eA1] at hA3; field_simp [hn1, hn2, hn3] at hA3 ⊢; linarith
    have eA_prev : (Nat.choose (n + 2) j : ℚ) = ((j : ℚ) + 1) / ((n : ℚ) + 3) * A := by
      field_simp [hn3]; linarith [hA0]
    have eB0 : (Nat.choose (n + (j + 1)) (j + 1) : ℚ) = ((n : ℚ) + 1) / ((j : ℚ) + 1) * B := by
      field_simp [hj1]; linarith [hB0]
    have eB1 : (Nat.choose (n + 1 + (j + 1)) (j + 1) : ℚ) = ((n : ℚ) + j + 2) / ((j : ℚ) + 1) * B := by
      field_simp [hj1]; linarith [hB1]
    have eB2 : (Nat.choose (n + 2 + (j + 1)) (j + 1) : ℚ) =
        ((n : ℚ) + j + 3) * ((n : ℚ) + j + 2) / (((n : ℚ) + 2) * ((j : ℚ) + 1)) * B := by
      rw [eB1] at hB2; field_simp [hn2, hj1] at hB2 ⊢; linarith
    have eB3 : (Nat.choose (n + 3 + (j + 1)) (j + 1) : ℚ) =
        ((n : ℚ) + j + 4) * ((n : ℚ) + j + 3) * ((n : ℚ) + j + 2) /
          (((n : ℚ) + 3) * ((n : ℚ) + 2) * ((j : ℚ) + 1)) * B := by
      rw [eB2] at hB3; field_simp [hn3, hn2, hj1] at hB3 ⊢; linarith
    have hG1_idx : n + (j + 1 + 1) = n + 1 + (j + 1) := by omega
    have hG0_B : (Nat.choose (n + (j + 1)) j : ℚ) = B := by
      rw [show n + (j + 1) = n + j + 1 by omega]
    rw [eA0, eA1, eA2, eA_prev, eB0, eB1, eB2, eB3, hG1_idx]
    rw [eB1, hG0_B]
    push_cast
    field_simp [hn1, hn2, hn3, hj1, h2j]
    ring

private lemma a245769_sum_range_ge {n N : ℕ} (h : n + 1 ≤ N) :
    a245769 n = ∑ k ∈ Finset.range N, Fterm n k := by
  unfold a245769 Fterm
  rw [Finset.sum_subset (Finset.range_mono h)]
  intro k _ hnot
  have hgt : n < k := by rw [Finset.mem_range] at hnot; omega
  rw [Nat.choose_eq_zero_of_lt hgt]
  simp

private lemma a245769_rec (n : ℕ) :
    ((n : ℚ) + 1) * a245769 n - (7 * (n : ℚ) + 15) * a245769 (n + 1) +
      (7 * (n : ℚ) + 13) * a245769 (n + 2) - ((n : ℚ) + 3) * a245769 (n + 3) = 0 := by
  rw [a245769_sum_range_ge (show n + 1 ≤ n + 4 by omega),
    a245769_sum_range_ge (show n + 1 + 1 ≤ n + 4 by omega),
    a245769_sum_range_ge (show n + 2 + 1 ≤ n + 4 by omega),
    a245769_sum_range_ge (show n + 3 + 1 ≤ n + 4 by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hcongr : ∑ k ∈ Finset.range (n + 4),
      (((n : ℚ) + 1) * Fterm n k - (7 * (n : ℚ) + 15) * Fterm (n + 1) k +
        (7 * (n : ℚ) + 13) * Fterm (n + 2) k - ((n : ℚ) + 3) * Fterm (n + 3) k) =
      ∑ k ∈ Finset.range (n + 4), (Gterm n (k + 1) - Gterm n k) :=
    Finset.sum_congr rfl (fun k _ => zeilberger_step n k)
  rw [hcongr, Finset.sum_range_sub (Gterm n) (n + 4)]
  have h0 : Gterm n 0 = 0 := by simp [Gterm]
  have htop : Gterm n (n + 4) = 0 := by
    simp only [Gterm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show n + 4 - 1 = n + 3 by omega, Nat.choose_eq_zero_of_lt (show n + 2 < n + 3 by omega),
      Nat.cast_zero, mul_zero, zero_mul]
  rw [h0, htop, sub_self]

/-! ### Part 3: Creative telescoping quadratic form and odd-integrality -/

private def Hform (n : ℚ) (u v w : ℚ) : ℚ :=
  (-n - n ^ 2) * u ^ 2 + (2 - 12 * n - 8 * n ^ 2) * v ^ 2 + (-1 - 2 * n - n ^ 2) * w ^ 2 +
    (7 + 15 * n + 8 * n ^ 2) * (u * v) + (-3 - 9 * n - 6 * n ^ 2) * (u * w) +
    (1 + 9 * n + 8 * n ^ 2) * (v * w)

private lemma sum_sq_eq_Hform (n : ℕ) (hn : 1 ≤ n) :
    6 * ∑ k ∈ Finset.range n, (a245769 k) ^ 2 =
      (n : ℚ) * Hform (n : ℚ) (a245769 (n - 1)) (a245769 n) (a245769 (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  -- n = 1 + m
  induction m with
  | zero =>
    have hb0 : a245769 0 = -1 := by simp [a245769]
    have hb1 : a245769 1 = 1 := by simp [a245769, Finset.sum_range_succ]; norm_num
    have hb2 : a245769 2 = 7 := by
      simp [a245769, Finset.sum_range_succ]
      have h1 : Nat.choose 4 2 = 6 := by decide
      rw [h1]; norm_num
    simp [hb0, hb1, hb2, Hform]
    norm_num
  | succ r ih =>
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Finset.sum_range_succ, mul_add, ih (by omega)]
    set s := 1 + r
    have hs : 1 ≤ s := by omega
    have hrec := a245769_rec (s - 1)
    rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega,
      show s - 1 + 3 = s + 2 by omega] at hrec
    have hscast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
      rw [Nat.cast_sub hs]; norm_num
    rw [hscast] at hrec
    have hd : (s : ℚ) + 2 ≠ 0 := by positivity
    -- Clear (s + 2)^2 and check the exact polynomial identity!
    have hrec' : ((s : ℚ) + 2) * a245769 (s + 2) =
        (7 * (s : ℚ) + 6) * a245769 (s + 1) - (7 * (s : ℚ) + 8) * a245769 s +
          (s : ℚ) * a245769 (s - 1) := by linarith
    have hz : a245769 (s + 2) =
        ((7 * (s : ℚ) + 6) * a245769 (s + 1) - (7 * (s : ℚ) + 8) * a245769 s +
          (s : ℚ) * a245769 (s - 1)) / ((s : ℚ) + 2) := by
      rw [eq_div_iff hd, mul_comm]; exact hrec'
    rw [show s + 1 - 1 = s by omega, show s + 1 + 1 = s + 2 by omega, hz]
    unfold Hform
    push_cast
    field_simp [hd]
    ring

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧ a268136 n = (m : ℚ) := by
  intro n hn
  rcases a245769_is_odd_int (n - 1) with ⟨u, ⟨a, rfl⟩, hu⟩
  rcases a245769_is_odd_int n with ⟨v, ⟨b, rfl⟩, hv⟩
  rcases a245769_is_odd_int (n + 1) with ⟨w, ⟨c, rfl⟩, hw⟩
  have hsum := sum_sq_eq_Hform n hn
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : a268136 n = Hform (n : ℚ) (a245769 (n - 1)) (a245769 n) (a245769 (n + 1)) / 2 := by
    unfold a268136
    field_simp [hne]
    linarith [hsum]
  rw [ha_eq, hu, hv, hw]
  set N : ℤ := (n : ℤ)
  set H_int : ℤ :=
    (-N - N ^ 2) * (2 * a + 1) ^ 2 + (2 - 12 * N - 8 * N ^ 2) * (2 * b + 1) ^ 2 +
      (-1 - 2 * N - N ^ 2) * (2 * c + 1) ^ 2 +
      (7 + 15 * N + 8 * N ^ 2) * ((2 * a + 1) * (2 * b + 1)) +
      (-3 - 9 * N - 6 * N ^ 2) * ((2 * a + 1) * (2 * c + 1)) +
      (1 + 9 * N + 8 * N ^ 2) * ((2 * b + 1) * (2 * c + 1))
  -- Show H_int ≡ 2 (mod 4) identically!
  have hmod4 : ∃ k : ℤ, H_int = 4 * k + 2 := by
    refine ⟨1 + 2 * N * a + 15 * N * a * b - 9 * N * a * c - N * a ^ 2 +
      9 * N * b * c - 12 * N * b ^ 2 - 2 * N * c - 2 * N * c ^ 2 +
      8 * N ^ 2 * a * b - 6 * N ^ 2 * a * c - N ^ 2 * a ^ 2 +
      8 * N ^ 2 * b * c - 8 * N ^ 2 * b ^ 2 - N ^ 2 * c ^ 2 +
      2 * a + 7 * a * b - 3 * a * c + 6 * b + b * c + 2 * b ^ 2 - 2 * c - c ^ 2, ?_⟩
    dsimp only [H_int]
    ring
  rcases hmod4 with ⟨k, hk⟩
  refine ⟨2 * k + 1, ⟨k, rfl⟩, ?_⟩
  have hcast : Hform (n : ℚ) ((2 * a + 1 : ℤ) : ℚ) ((2 * b + 1 : ℤ) : ℚ) ((2 * c + 1 : ℤ) : ℚ) =
      (H_int : ℚ) := by
    dsimp only [Hform, H_int, N]
    push_cast; ring
  rw [hcast, hk]
  push_cast; ring

end OMA.A268136Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268136.main :=
  OMA.A268136Proof.main_proof
