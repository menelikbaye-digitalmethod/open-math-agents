import OMAStatements.S_oeis_a036987

open Finset OMA.S_oeis_a036987

private theorem left_edge {n : ℕ} (hn : 0 < n) : T n 1 = 1 := by
  rw [T]
  simp [hn.ne']

private theorem right_edge {n : ℕ} (hn : 0 < n) : T 1 n = 1 := by
  rw [T]
  simp [hn.ne']

private theorem exchange (n k : ℕ) : T n k = T k n := by
  by_cases h : n = k
  · rw [h]
  by_cases hn : n = 0
  · subst n
    conv_lhs => rw [T]
    conv_rhs => rw [T]
    simp
  by_cases hk : k = 0
  · subst k
    conv_lhs => rw [T]
    conv_rhs => rw [T]
    simp
  by_cases hne : n = 1
  · subst n
    rw [left_edge (Nat.pos_of_ne_zero hk), right_edge (Nat.pos_of_ne_zero hk)]
  by_cases hke : k = 1
  · subst k
    rw [left_edge (Nat.pos_of_ne_zero hn), right_edge (Nat.pos_of_ne_zero hn)]
  conv_lhs => rw [T]
  conv_rhs => rw [T]
  rcases lt_or_gt_of_ne h with h | h
  · simp [hn, hk, hne, hke, Nat.le_of_lt h, Nat.not_le_of_gt h]
  · simp [hn, hk, hne, hke, Nat.le_of_lt h, Nat.not_le_of_gt h]

private theorem recurrence {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    T n k = - ∑ j ∈ range (k - 1), T (n - (j + 1)) k := by
  conv_lhs => rw [T]
  have h1 : n ≠ 0 := by omega
  have h2 : k ≠ 0 := by omega
  have h3 : n ≠ 1 := by omega
  have h4 : k ≠ 1 := by omega
  simp [h1, h2, h3, h4, hn]

private theorem period {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T (n + k) k = T n k := by
  by_cases he : k = 1
  · subst k
    rw [left_edge (by omega), left_edge hn]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let x := n + (m + 2) - 1
  have h₀ : m + 2 ≤ x := by dsimp [x]; omega
  have hx : x + 1 = n + (m + 2) := by dsimp [x]; omega
  have hprev := recurrence (k := m + 2) (by omega) h₀
  have hnext := recurrence (n := x + 1) (k := m + 2) (by omega) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega, sum_range_succ] at hprev
  rw [show m + 2 - 1 = m + 1 by omega, sum_range_succ'] at hnext
  have hterms : (∑ j ∈ range m, T (x + 1 - (j + 1 + 1)) (m + 2)) =
      ∑ j ∈ range m, T (x - (j + 1)) (m + 2) := by
    apply sum_congr rfl
    intro j _
    congr 1
    omega
  rw [hterms, show x + 1 - (0 + 1) = x by omega] at hnext
  rw [show x - (m + 1) = n by dsimp [x]; omega] at hprev
  rw [← hx]
  linarith

private theorem gcd_value {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T n k = T (n.gcd k) (n.gcd k) := by
  have aux : ∀ s n k : ℕ, n + k = s → 0 < n → 0 < k →
      T n k = T (n.gcd k) (n.gcd k) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro n k hsum hn hk
      rcases lt_trichotomy n k with h | rfl | h
      · let t := k - n
        have htn : t + n = k := by dsimp [t]; omega
        have ht : 0 < t := by dsimp [t]; omega
        have hv := ih (t + n) (by omega) t n rfl ht hn
        have hg : (t + n).gcd n = t.gcd n := Nat.gcd_add_self_left n t
        rw [exchange n k, ← htn, period ht hn, hv, Nat.gcd_comm n, hg]
      · simp
      · let t := n - k
        have htk : t + k = n := by dsimp [t]; omega
        have ht : 0 < t := by dsimp [t]; omega
        have hv := ih (t + k) (by omega) t k rfl ht hk
        have hg : (t + k).gcd k = t.gcd k := Nat.gcd_add_self_left k t
        rw [← htk, period ht hk, hv, hg]
  exact aux (n + k) n k rfl hn hk

private theorem row_total {n : ℕ} (hn : 1 < n) :
    ∑ i ∈ range n, T n (i + 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ]
  have h := recurrence (n := m + 2) (k := m + 2) (by omega) le_rfl
  rw [show m + 2 - 1 = m + 1 by omega] at h
  have h' : (∑ j ∈ range (m + 1), T (m + 2 - (j + 1)) (m + 2)) =
      ∑ i ∈ range (m + 1), T (m + 2) (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i => T (m + 2) (i + 1))]
    apply sum_congr rfl
    intro j hj
    rw [exchange (m + 2 - (j + 1)) (m + 2)]
    congr 1
    have hj' := Finset.mem_range.mp hj
    omega
  rw [h'] at h
  change (∑ i ∈ range (m + 1), T (m + 2) (i + 1)) + T (m + 2) (m + 2) = 0
  omega

private theorem pair_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

private theorem block_sum (f : ℕ → ℤ) (m r : ℕ)
    (h : ∀ j : ℕ, f (j + m) = f j) :
    ∑ j ∈ range (r * m), f j = (r : ℤ) * ∑ j ∈ range m, f j := by
  have shift (s j : ℕ) : f (s * m + j) = f j := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show (s + 1) * m + j = (s * m + j) + m by ring, h, ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (r + 1) * m = r * m + m by ring, sum_range_add, ih]
    simp only [shift, Nat.cast_succ]
    ring

private theorem odd_block (m : ℕ) (hm : Odd m) :
    ∑ j ∈ range m, T m (2 * j + 1) = ∑ i ∈ range m, T m (i + 1) := by
  have hm1 := Nat.odd_iff.mp hm
  have hm0 : 0 < m := hm.pos
  let q (j : ℕ) := if 2 * j < m then 2 * j else 2 * j - m
  apply sum_bij (fun j _ => q j)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    by_cases hh : 2 * j < m
    · simpa [q, hh]
    · simp [q, hh]
      omega
  · intro j hj k hk he
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    dsimp [q] at he
    split at he <;> split at he <;> omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hh : i % 2 = 0
    · refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
      have hlt : 2 * (i / 2) < m := by omega
      simp [q, hlt]
      omega
    · refine ⟨(i + m) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      have hlt : ¬ 2 * ((i + m) / 2) < m := by omega
      simp [q, hlt]
      omega
  · intro j hj
    by_cases hh : 2 * j < m
    · simp [q, hh]
    · simp only [q, if_neg hh]
      rw [exchange m (2 * j + 1), exchange m (2 * j - m + 1)]
      have hj' : 2 * j + 1 = (2 * j - m + 1) + m := by omega
      rw [hj', period (by omega) hm0]

private theorem odd_subrow (m s j : ℕ) (hm : 0 < m) :
    T (2 ^ s * m) (2 * j + 1) = T m (2 * j + 1) := by
  have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
  have hcop : Nat.Coprime (2 ^ s) (2 * j + 1) :=
    (Nat.coprime_two_left.mpr ho).pow_left s
  have hg := hcop.gcd_mul_left_cancel m
  rw [gcd_value (n := 2 ^ s * m) (k := 2 * j + 1) (by positivity) (by omega),
    hg, ← gcd_value hm (by omega)]

private theorem odd_period (m : ℕ) (hm : 0 < m) (j : ℕ) :
    T m (2 * (j + m) + 1) = T m (2 * j + 1) := by
  rw [exchange m (2 * (j + m) + 1), exchange m (2 * j + 1)]
  rw [show 2 * (j + m) + 1 = (2 * j + 1 + m) + m by omega,
    period (by omega) hm, period (by omega) hm]

private theorem signed_even (r : ℕ) (hr : 0 < r) :
    ∑ i ∈ range (2 * r), (if i % 2 = 0 then T (2 * r) (i + 1) else -T (2 * r) (i + 1)) =
      2 * ∑ i ∈ range r, T (2 * r) (2 * i + 1) := by
  have hu := row_total (n := 2 * r) (by omega)
  rw [pair_sum (fun i => T (2 * r) (i + 1)), sum_add_distrib] at hu
  rw [pair_sum]
  have hz : ∀ i : ℕ, (2 * i) % 2 = 0 := by omega
  have ho : ∀ i : ℕ, (2 * i + 1) % 2 ≠ 0 := by omega
  simp only [hz, ho, if_true, if_false, ← sub_eq_add_neg, sum_sub_distrib]
  omega

open Classical in
private theorem signed_value (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, (-1 : ℤ) ^ ((n - 1) * i) * T n (i + 1) =
      if ∃ j : ℕ, n = 2 ^ j then (n : ℤ) else 0 := by
  classical
  by_cases hone : n = 1
  · subst n
    simp [left_edge (by decide : 0 < 1), show ∃ j : ℕ, 1 = 2 ^ j from ⟨0, rfl⟩]
  by_cases hpar : n % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2 * r := ⟨n / 2, by omega⟩
    have hr : 0 < r := by omega
    obtain ⟨s, m, hm, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
    have hm0 : 0 < m := hm.pos
    have hsgn (i : ℕ) : (-1 : ℤ) ^ ((2 * r - 1) * i) = if i % 2 = 0 then 1 else -1 := by
      have hh : (2 * r - 1) % 2 = 1 := by omega
      simp [neg_one_pow_eq_ite, Nat.even_iff, Nat.mul_mod, hh]
    have hs : (∑ i ∈ range (2 * r), (-1 : ℤ) ^ ((2 * r - 1) * i) * T (2 * r) (i + 1)) =
        2 * ∑ i ∈ range r, T (2 * r) (2 * i + 1) := by
      rw [← signed_even r hr]
      apply sum_congr rfl
      intro i _
      rw [hsgn]
      split <;> simp
    have hprod : 2 * r = 2 ^ (s + 1) * m := by
      rw [hsplit, pow_succ]
      ring
    have hoddSum : (∑ i ∈ range r, T (2 * r) (2 * i + 1)) =
        (2 : ℤ) ^ s * ∑ i ∈ range m, T m (i + 1) := by
      simp_rw [hprod, odd_subrow m (s + 1) _ hm0]
      rw [hsplit, block_sum (fun j => T m (2 * j + 1)) m (2 ^ s) (odd_period m hm0),
        odd_block m hm, Nat.cast_pow, Nat.cast_ofNat]
    rw [hs, hoddSum]
    by_cases hm1 : m = 1
    · subst m
      have hx : ∃ j : ℕ, 2 * r = 2 ^ j := ⟨s + 1, by simpa using hprod⟩
      rw [if_pos hx]
      simp [left_edge (by decide : 0 < 1), hsplit]
    · have hx : ¬ ∃ j : ℕ, 2 * r = 2 ^ j := by
        rintro ⟨j, hj⟩
        have hd : m ∣ (2 : ℕ) ^ j := ⟨2 ^ (s + 1), by rw [← hj, hprod]; ring⟩
        have hcop : Nat.Coprime (2 ^ j) m := (Nat.coprime_two_left.mpr hm).pow_left j
        have hg : (2 ^ j).gcd m = m := Nat.gcd_eq_right hd
        exact hm1 (hg.symm.trans hcop)
      rw [if_neg hx, row_total (by omega : 1 < m)]
      simp
  · have hrem : (n - 1) % 2 = 0 := by omega
    have hsgn (i : ℕ) : (-1 : ℤ) ^ ((n - 1) * i) = 1 := by
      simp [neg_one_pow_eq_ite, Nat.even_iff, Nat.mul_mod, hrem]
    have hnopow : ¬ ∃ j : ℕ, n = 2 ^ j := by
      rintro ⟨j, hj⟩
      cases j with
      | zero => exact hone (by simpa using hj)
      | succ j =>
        have hd : 2 ∣ n := ⟨2 ^ j, by rw [hj, pow_succ, Nat.mul_comm]⟩
        exact hpar (Nat.mod_eq_zero_of_dvd hd)
    rw [if_neg hnopow]
    simp_rw [hsgn, one_mul]
    exact row_total (by omega)

private theorem shift_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ k ∈ Icc 1 n, f k := by
  apply sum_bij (fun i _ => i + 1)
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro k hk
    have := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a036987.main := by
  classical
  intro n hn
  rw [← shift_sum]
  have hf (i : ℕ) :
      (T n (i + 1) : ℝ) * Real.cos (Real.pi * ((n : ℝ) - 1) * (((i + 1 : ℕ) : ℝ) - 1)) =
        (( (-1 : ℤ) ^ ((n - 1) * i) * T n (i + 1) : ℤ) : ℝ) := by
    have harg : Real.pi * ((n : ℝ) - 1) * (((i + 1 : ℕ) : ℝ) - 1) =
        (((n - 1) * i : ℕ) : ℝ) * Real.pi := by
      rw [Nat.cast_mul, Nat.cast_sub hn]
      push_cast
      ring
    rw [harg, Real.cos_nat_mul_pi]
    push_cast
    ring
  simp_rw [hf, ← Int.cast_sum]
  rw [signed_value n hn]
  unfold a
  rw [Nat.sub_add_cancel hn]
  by_cases h : ∃ j : ℕ, n = 2 ^ j
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [h, hn0]
  · simp [h]