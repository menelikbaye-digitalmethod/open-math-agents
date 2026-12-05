import OMAStatements.S_oeis_a289405

/-! Colin Barker's generating function and recurrence for OEIS A289405 (Rule 566, diagonal from the origin
to the corner, base 10). The automaton lemmas (symmetry, light cone, the frontier and `state_diag_nat`:
the cell (k, k) is ON at stage t iff 2k <= t) are copied from the merged proofs/oeis-a289404.lean (same
rule and definitions; that sequence reads the diagonal from the corner). Hence 9 a(n) = 10^(n+1) - 10^(n - n/2). -/

section Rule566Proof
open OMA.S_oeis_a289405
open PowerSeries

lemma state_swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, and_comm]
  | succ t ih =>
    intro x y
    change step (state t) y x = step (state t) x y
    unfold step
    rw [ih y x, ih (y - 1) x, ih (y + 1) x, ih y (x - 1), ih y (x + 1)]
    congr 1; omega

lemma abs_step_lb (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma state_out (t : ℕ) : ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = false := by
  induction t with
  | zero =>
    intro x y h
    have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
    simp [state, hne]
  | succ t ih =>
    intro x y h
    change step (state t) x y = false
    unfold step
    have hx := abs_step_lb x
    have hy := abs_step_lb y
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

lemma state_frontier (t : ℕ) :
    ∀ u v : ℕ, u + v = t → state t (u : ℤ) (v : ℤ) = true := by
  induction t with
  | zero =>
    intro u v h
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨by omega, by omega⟩
    decide
  | succ t ih =>
    intro u v h
    change step (state t) (u : ℤ) (v : ℤ) = true
    unfold step
    have hc : state t (u : ℤ) (v : ℤ) = false := by
      apply state_out
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      omega
    have he : state t ((u : ℤ) + 1) (v : ℤ) = false := by
      apply state_out; cases abs_cases ((u : ℤ) + 1) <;> cases abs_cases (v : ℤ) <;> omega
    have hs : state t (u : ℤ) ((v : ℤ) + 1) = false := by
      apply state_out; cases abs_cases (u : ℤ) <;> cases abs_cases ((v : ℤ) + 1) <;> omega
    rw [hc, he, hs]
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · have hv : 1 ≤ v := by omega
      have hw : state t ((0 : ℤ) - 1) (v : ℤ) = false := by
        apply state_out; cases abs_cases ((0 : ℤ) - 1) <;> cases abs_cases (v : ℤ) <;> omega
      have hvm1 : ((v : ℤ) - 1) = ((v - 1 : ℕ) : ℤ) := by omega
      have hn : state t 0 ((v : ℤ) - 1) = true := by
        rw [hvm1]; exact ih 0 (v - 1) (by omega)
      simp only [Nat.cast_zero, hw, hn]
      decide
    · have hum1 : ((u : ℤ) - 1) = ((u - 1 : ℕ) : ℤ) := by omega
      have hw : state t ((u : ℤ) - 1) (v : ℤ) = true := by
        rw [hum1]; exact ih (u - 1) v (by omega)
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · have hn : state t (u : ℤ) ((0 : ℤ) - 1) = false := by
          apply state_out; cases abs_cases (u : ℤ) <;> cases abs_cases ((0 : ℤ) - 1) <;> omega
        simp only [Nat.cast_zero] at hw hn ⊢
        rw [hw, hn]
        decide
      · have hvm1 : ((v : ℤ) - 1) = ((v - 1 : ℕ) : ℤ) := by omega
        have hn : state t (u : ℤ) ((v : ℤ) - 1) = true := by
          rw [hvm1]; exact ih u (v - 1) (by omega)
        rw [hw, hn]
        decide

lemma state_diag_stay (t : ℕ) (x : ℤ) (h : state t x x = true) : state (t + 1) x x = true := by
  change step (state t) x x = true
  unfold step
  rw [h, state_swap t x (x - 1), state_swap t x (x + 1)]
  cases state t x (x - 1) <;> cases state t x (x + 1) <;> decide

lemma state_diag_true (k : ℕ) : ∀ t : ℕ, 2 * k ≤ t → state t (k : ℤ) (k : ℤ) = true := by
  intro t ht
  obtain ⟨d, rfl⟩ : ∃ d, t = 2 * k + d := ⟨t - 2 * k, by omega⟩
  induction d with
  | zero =>
    simpa using state_frontier (2 * k) k k (by omega)
  | succ d ih =>
    have heq : 2 * k + (d + 1) = (2 * k + d) + 1 := by omega
    rw [heq]
    exact state_diag_stay (2 * k + d) (k : ℤ) (ih (by omega))

lemma state_diag_nat (t k : ℕ) : state t (k : ℤ) (k : ℤ) = decide (2 * k ≤ t) := by
  by_cases h : 2 * k ≤ t
  · rw [state_diag_true k t h, decide_eq_true h]
  · have hout : (t : ℤ) < |(k : ℤ)| + |(k : ℤ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
    rw [state_out t (k : ℤ) (k : ℤ) hout, decide_eq_false h]


lemma partial10 (n m : ℕ) (hm : m ≤ n) :
    9 * (∑ k ∈ Finset.range (m + 1), (10 : ℤ) ^ (n - k)) = 10 ^ (n + 1) - 10 ^ (n - m) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have hp : (10 : ℤ) ^ (n - m) = 10 ^ (n - (m + 1)) * 10 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp]
    ring

lemma closed (n : ℕ) : 9 * a n = 10 ^ (n + 1) - 10 ^ (n - n / 2) := by
  unfold a
  have hterm : ∀ k ∈ Finset.range (n + 1), (if state n k k then (10 : ℤ) ^ (n - k) else 0) =
      if k ≤ n / 2 then (10 : ℤ) ^ (n - k) else 0 := by
    intro k _
    rw [state_diag_nat]
    by_cases h : k ≤ n / 2
    · simp [h, show 2 * k ≤ n by omega]
    · simp [h, show ¬ 2 * k ≤ n by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  rw [show (Finset.range (n + 1)).filter (fun k => k ≤ n / 2) = Finset.range (n / 2 + 1) by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega]
  exact partial10 n (n / 2) (by omega)

lemma ev (m : ℕ) : (a (2 * m) : ℚ) = (10 ^ (2 * m + 1) - 10 ^ m) / 9 := by
  have h := closed (2 * m)
  rw [show 2 * m - 2 * m / 2 = m by omega] at h
  have hq : (9 * a (2 * m) : ℚ) = 10 ^ (2 * m + 1) - 10 ^ m := by exact_mod_cast h
  linarith

lemma od (m : ℕ) : (a (2 * m + 1) : ℚ) = (10 ^ (2 * m + 2) - 10 ^ (m + 1)) / 9 := by
  have h := closed (2 * m + 1)
  rw [show 2 * m + 1 - (2 * m + 1) / 2 = m + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h
  have hq : (9 * a (2 * m + 1) : ℚ) = 10 ^ (2 * m + 2) - 10 ^ (m + 1) := by exact_mod_cast h
  linarith

private lemma recurrence (n : ℕ) (hn : 2 < n) :
    (a n : ℚ) = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
    rw [show 2 * (p + 2) - 1 = 2 * (p + 1) + 1 by omega, show 2 * (p + 2) - 2 = 2 * (p + 1) by omega, show 2 * (p + 2) - 3 = 2 * (p + 0) + 1 by omega]
    rw [ev (p + 2), od (p + 1), ev (p + 1), od (p + 0)]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (p + 1) + 1 - 1 = 2 * (p + 1) by omega, show 2 * (p + 1) + 1 - 2 = 2 * (p + 0) + 1 by omega, show 2 * (p + 1) + 1 - 3 = 2 * (p + 0) by omega]
    rw [od (p + 1), ev (p + 1), od (p + 0), ev (p + 0)]
    ring

private lemma v0 : (a 0 : ℚ) = 1 := by have h := ev 0; norm_num at h; exact_mod_cast h
private lemma v1 : (a 1 : ℚ) = 10 := by have h := od 0; norm_num at h; exact_mod_cast h
private lemma v2 : (a 2 : ℚ) = 110 := by have h := ev 1; norm_num at h; exact_mod_cast h

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 3) : ℚ) + (-10 : ℚ) * (a (m + 2) : ℚ) + (-10 : ℚ) * (a (m + 1) : ℚ) + (100 : ℚ) * (a m : ℚ) = 0 := by
  have h := recurrence (m + 3) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = 1 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-10 : ℚ) * (S * X ^ 1) + PowerSeries.C (-10 : ℚ) * (S * X ^ 2) + PowerSeries.C (100 : ℚ) * (S * X ^ 3) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hr := recD m
    simp
    linarith

end Rule566Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289405.main :=
  ⟨generating_function, recurrence⟩
