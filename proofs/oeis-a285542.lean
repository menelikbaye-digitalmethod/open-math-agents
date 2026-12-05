import OMAStatements.S_oeis_a285542

/-! Colin Barker's conjectures for OEIS A285542 (Rule 35, diagonal from the corner to the origin, base 2).
The automaton lemmas (symmetries, light cone, `state_parity`, `state_even_diag`) and the base-generic
readout sums `a_odd_corner_nat` / `a_even_corner_nat` are copied from the merged proofs/oeis-a285540.lean
(same rule and definitions, read in base 10). Hence a(2m) = 2^(m+1) - 1 and a(2m+1) = 2^(2m+2) - 1. -/

section Rule35Proof
open OMA.S_oeis_a285542

lemma state_swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero =>
    intro x y
    simp only [state, and_comm]
  | succ t ih =>
    intro x y
    change step (state t) y x = step (state t) x y
    unfold step
    rw [ih y x, ih (y - 1) x, ih (y + 1) x, ih y (x - 1), ih y (x + 1)]
    congr 1
    omega

lemma state_neg (t : ℕ) : ∀ x y : ℤ, state t (-x) (-y) = state t x y := by
  induction t with
  | zero =>
    intro x y
    simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (state t) (-x) (-y) = step (state t) x y
    unfold step
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    have h3 : -y - 1 = -(y + 1) := by omega
    have h4 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, h3, h4, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1
    omega

lemma abs_step_lb (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma state_out_cone (t : ℕ) : ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro x y h
    have hne : ¬(x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    simp [state, hne]
  | succ t ih =>
    intro x y h
    change step (state t) x y = decide ((t + 1) % 2 = 1)
    unfold step
    have hx := abs_step_lb x
    have hy := abs_step_lb y
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht1 : (t + 1) % 2 = 1 := by omega
      simp only [ht, ht1]
      decide
    · have ht1 : (t + 1) % 2 = 0 := by omega
      simp only [ht, ht1]
      decide

lemma step_from_even (g : ℤ → ℤ → Bool) (hg : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → g x y = false)
    (x y : ℤ) (hxy : (x + y) % 2 = 0) : step g x y = true := by
  unfold step
  rw [hg (x - 1) y (by omega), hg (x + 1) y (by omega),
      hg x (y - 1) (by omega), hg x (y + 1) (by omega)]
  cases g x y <;> decide

lemma state_parity (m : ℕ) :
    (∀ x y : ℤ, (x + y) % 2 ≠ 0 → state (2 * m) x y = false) ∧
    (∀ x y : ℤ, (x + y) % 2 = 0 → state (2 * m + 1) x y = true) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hne : ¬(x = 0 ∧ y = 0) := by omega
      simp [state, hne]
    · intro x y hxy
      exact step_from_even (state 0) (fun u v huv => by
        have hne : ¬(u = 0 ∧ v = 0) := by omega
        simp [state, hne]) x y hxy
  | succ m ih =>
    have heven : ∀ x y : ℤ, (x + y) % 2 ≠ 0 → state (2 * (m + 1)) x y = false := by
      intro x y hxy
      have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hm]
      change step (state (2 * m + 1)) x y = false
      unfold step
      rw [ih.2 (x - 1) y (by omega), ih.2 (x + 1) y (by omega),
          ih.2 x (y - 1) (by omega), ih.2 x (y + 1) (by omega)]
      cases state (2 * m + 1) x y <;> decide
    exact ⟨heven, fun x y hxy => step_from_even (state (2 * (m + 1))) heven x y hxy⟩

lemma state_even_diag_le (m : ℕ) : ∀ i : ℕ, i ≤ m → state (2 * m) (i : ℤ) (i : ℤ) = true := by
  induction m with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    decide
  | succ m ih =>
    have h_off : ∀ j : ℕ, j ≤ m → state (2 * m + 1) ((j : ℤ) + 1) (j : ℤ) = false := by
      intro j hj
      change step (state (2 * m)) ((j : ℤ) + 1) (j : ℤ) = false
      unfold step
      have hc : state (2 * m) ((j : ℤ) + 1) (j : ℤ) = false :=
        (state_parity m).1 _ _ (by omega)
      have hl : state (2 * m) ((j : ℤ) + 1 - 1) (j : ℤ) = true := by
        have heq : (j : ℤ) + 1 - 1 = (j : ℤ) := by omega
        rw [heq]
        exact ih j hj
      rw [hc, hl]
      cases state (2 * m) ((j : ℤ) + 1 + 1) (j : ℤ) <;>
        cases state (2 * m) ((j : ℤ) + 1) ((j : ℤ) - 1) <;>
        cases state (2 * m) ((j : ℤ) + 1) ((j : ℤ) + 1) <;> decide
    intro i hi
    have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hm]
    change step (state (2 * m + 1)) (i : ℤ) (i : ℤ) = true
    unfold step
    have hc : state (2 * m + 1) (i : ℤ) (i : ℤ) = true :=
      (state_parity m).2 _ _ (by omega)
    rw [hc, state_swap (2 * m + 1) ((i : ℤ) - 1) (i : ℤ),
        state_swap (2 * m + 1) ((i : ℤ) + 1) (i : ℤ)]
    by_cases him : i ≤ m
    · rw [h_off i him]
      cases state (2 * m + 1) ((i : ℤ) - 1) (i : ℤ) <;> decide
    · have hieq : i = m + 1 := by omega
      subst hieq
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [hsub, hcast, state_swap (2 * m + 1) ((m : ℤ) + 1) (m : ℤ), h_off m (le_refl m)]
      cases state (2 * m + 1) ((m : ℤ) + 1 + 1) ((m : ℤ) + 1) <;> decide

lemma state_even_diag (m i : ℕ) : state (2 * m) (i : ℤ) (i : ℤ) = decide (i ≤ m) := by
  by_cases h : i ≤ m
  · rw [state_even_diag_le m i h, decide_eq_true h]
  · have hout : ((2 * m : ℕ) : ℤ) < |(i : ℤ)| + |(i : ℤ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg i)]
      omega
    rw [state_out_cone (2 * m) (i : ℤ) (i : ℤ) hout, decide_eq_false h]
    have hmod : (2 * m) % 2 = 0 := by omega
    simp [hmod]

lemma geom_sum_int (b : ℤ) (k : ℕ) :
    (b - 1) * (∑ i ∈ Finset.range k, b ^ i) = b ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_pow_rev_nat (b k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), b ^ (k - i)) = ∑ i ∈ Finset.range (k + 1), b ^ i := by
  have := Finset.sum_range_reflect (fun i => b ^ i) (k + 1)
  simpa [Nat.succ_sub_succ_eq_sub] using this

lemma a_odd_corner_nat (b m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1 + 1),
      (state (2 * m + 1) ((i : ℤ) - ↑(2 * m + 1)) ((i : ℤ) - ↑(2 * m + 1))).toNat *
        b ^ (2 * m + 1 - i)) =
    ∑ i ∈ Finset.range (2 * m + 2), b ^ i := by
  have hterm : ∀ i ∈ Finset.range (2 * m + 1 + 1),
      (state (2 * m + 1) ((i : ℤ) - ↑(2 * m + 1)) ((i : ℤ) - ↑(2 * m + 1))).toNat *
        b ^ (2 * m + 1 - i) = b ^ (2 * m + 1 - i) := by
    intro i _
    have hp : state (2 * m + 1) ((i : ℤ) - ↑(2 * m + 1)) ((i : ℤ) - ↑(2 * m + 1)) = true :=
      (state_parity m).2 _ _ (by omega)
    rw [hp]
    simp
  rw [Finset.sum_congr rfl hterm]
  exact sum_pow_rev_nat b (2 * m + 1)

lemma a_even_corner_nat (b m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1),
      (state (2 * m) ((i : ℤ) - ↑(2 * m)) ((i : ℤ) - ↑(2 * m))).toNat * b ^ (2 * m - i)) =
    ∑ i ∈ Finset.range (m + 1), b ^ i := by
  have hsplit : 2 * m + 1 = m + (m + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range m,
      (state (2 * m) ((i : ℤ) - ↑(2 * m)) ((i : ℤ) - ↑(2 * m))).toNat * b ^ (2 * m - i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hneg : ((i : ℤ) - ↑(2 * m)) = -(((2 * m - i : ℕ) : ℤ)) := by omega
    rw [hneg, state_neg, state_even_diag]
    have : ¬(2 * m - i ≤ m) := by omega
    simp [this]
  have h2 : ∑ j ∈ Finset.range (m + 1),
      (state (2 * m) (((m + j : ℕ) : ℤ) - ↑(2 * m)) (((m + j : ℕ) : ℤ) - ↑(2 * m))).toNat *
        b ^ (2 * m - (m + j)) =
      ∑ j ∈ Finset.range (m + 1), b ^ (m - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hneg : (((m + j : ℕ) : ℤ) - ↑(2 * m)) = -(((m - j : ℕ) : ℤ)) := by omega
    have hsub : 2 * m - (m + j) = m - j := by omega
    rw [hneg, hsub, state_neg, state_even_diag]
    have : m - j ≤ m := by omega
    simp [this]
  rw [h1, zero_add, h2]
  exact sum_pow_rev_nat b m


lemma ev (m : ℕ) (_hm : 0 ≤ m) : (a (2 * m) : ℚ) = 2 ^ (m + 1) - 1 := by
  have h := a_even_corner_nat 2 m
  have ha : a (2 * m) = ∑ i ∈ Finset.range (m + 1), 2 ^ i := h
  have hg := geom_sum_int 2 (m + 1)
  have hz : (a (2 * m) : ℤ) = 2 ^ (m + 1) - 1 := by
    rw [ha, Nat.cast_sum]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact_mod_cast hz

lemma od (m : ℕ) (_hm : 0 ≤ m) : (a (2 * m + 1) : ℚ) = 2 ^ (2 * m + 2) - 1 := by
  have h := a_odd_corner_nat 2 m
  have ha : a (2 * m + 1) = ∑ i ∈ Finset.range (2 * m + 2), 2 ^ i := h
  have hg := geom_sum_int 2 (2 * m + 2)
  have hz : (a (2 * m + 1) : ℤ) = 2 ^ (2 * m + 2) - 1 := by
    rw [ha, Nat.cast_sum]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact_mod_cast hz

lemma closed_form (n : ℕ) : (a n : ℚ) = -1 - (-2) ^ n + 2 ^ n + 2 ^ (n / 2) * (1 + (-1) ^ n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by ring⟩
    rw [ev m (by omega), show 2 * m / 2 = m by omega, he.neg_pow, he.neg_one_pow]
    ring
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [od m (by omega), show (2 * m + 1) / 2 = m by omega, ho.neg_pow, ho.neg_one_pow]
    ring

open PowerSeries

private lemma recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℚ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) - 1 = 2 * (p + 2) + 1 by omega, show 2 * (p + 3) - 2 = 2 * (p + 2) by omega, show 2 * (p + 3) - 3 = 2 * (p + 1) + 1 by omega, show 2 * (p + 3) - 4 = 2 * (p + 1) by omega, show 2 * (p + 3) - 5 = 2 * (p + 0) + 1 by omega]
    rw [ev (p + 3) (by omega), od (p + 2) (by omega), ev (p + 2) (by omega), od (p + 1) (by omega), ev (p + 1) (by omega), od (p + 0) (by omega)]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
    rw [show 2 * (p + 2) + 1 - 1 = 2 * (p + 2) by omega, show 2 * (p + 2) + 1 - 2 = 2 * (p + 1) + 1 by omega, show 2 * (p + 2) + 1 - 3 = 2 * (p + 1) by omega, show 2 * (p + 2) + 1 - 4 = 2 * (p + 0) + 1 by omega, show 2 * (p + 2) + 1 - 5 = 2 * (p + 0) by omega]
    rw [od (p + 2) (by omega), ev (p + 2) (by omega), od (p + 1) (by omega), ev (p + 1) (by omega), od (p + 0) (by omega), ev (p + 0) (by omega)]
    ring

private lemma v0 : (a 0 : ℚ) = 1 := by have h := ev 0 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v1 : (a 1 : ℚ) = 3 := by have h := od 0 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v2 : (a 2 : ℚ) = 3 := by have h := ev 1 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v3 : (a 3 : ℚ) = 15 := by have h := od 1 (by norm_num); norm_num at h; exact_mod_cast h
private lemma v4 : (a 4 : ℚ) = 7 := by have h := ev 2 (by norm_num); norm_num at h; exact_mod_cast h

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 5) : ℚ) + (-1 : ℚ) * (a (m + 4) : ℚ) + (-6 : ℚ) * (a (m + 3) : ℚ) + (6 : ℚ) * (a (m + 2) : ℚ) + (8 : ℚ) * (a (m + 1) : ℚ) + (-8 : ℚ) * (a m : ℚ) = 0 := by
  have h := recurrence (m + 5) (by omega)
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X - 6 * X ^ 2 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-1 : ℚ) * (S * X ^ 1) + PowerSeries.C (-6 : ℚ) * (S * X ^ 2) + PowerSeries.C (6 : ℚ) * (S * X ^ 3) + PowerSeries.C (8 : ℚ) * (S * X ^ 4) + PowerSeries.C (-8 : ℚ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 2 * X - 6 * X ^ 2 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (2 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (-6 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := recD m
    simp
    linarith

end Rule35Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285542.main :=
  ⟨generating_function, closed_form, recurrence⟩
