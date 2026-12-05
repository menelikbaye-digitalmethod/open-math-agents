import OMAStatements.S_oeis_a266753

/-! Conjectures of Colin Barker and Yosu Yurramendi for OEIS A266753 (Rule 163, read in base 2). The
description of the automaton (`live`, `state_iff`) and the base-generic sum lemmas are copied from the merged
proofs/oeis-a266752.lean (same rule and definitions, read in base 10); in base 2 the readout gives
a(t) = (7*4^t - 4)/6 for t >= 1, from which every listed conjecture follows. -/

open OMA.S_oeis_a266753

private def live (t : ℕ) (i : ℤ) : Prop :=
    (t = 0 ∧ (i = 0)) ∨
    (1 ≤ t ∧ t % 2 = 0 ∧ ((-(t : ℤ) ≤ i ∧ i ≤ t ∧ (((i + (t : ℤ)) % 2 = 1 ∧ ¬(i = -(t : ℤ) ∨ i = -(t : ℤ) + 1)) ∨ (¬((i + (t : ℤ)) % 2 = 1) ∧ (i = -(t : ℤ) ∨ i = -(t : ℤ) + 1)))) ∨ ((i < -(t : ℤ) ∨ (t : ℤ) < i)))) ∨
    (1 ≤ t ∧ t % 2 = 1 ∧ ((-(t : ℤ) ≤ i ∧ i ≤ t ∧ (((i + (t : ℤ)) % 2 = 1 ∧ ¬(i = -(t : ℤ) ∨ i = -(t : ℤ) + 1)) ∨ (¬((i + (t : ℤ)) % 2 = 1) ∧ (i = -(t : ℤ) ∨ i = -(t : ℤ) + 1)))) ∨ ((i < -(t : ℤ) ∨ (t : ℤ) < i))))

private lemma table (l c r : Bool) :
    eca 163 l c r = true ↔ (l = false ∧ c = false) ∨ (l = true ∧ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 4000000 in
private lemma state_iff (t : ℕ) (i : ℤ) : state t i = true ↔ live t i := by
  induction t generalizing i with
  | zero => simp [state, live]
  | succ t ih =>
    rw [state, table]
    simp only [Bool.eq_false_iff, ne_eq, ih]
    rcases Nat.lt_or_ge t 1 with h | h
    · simp only [live]
      interval_cases t <;> omega
    · simp only [live, eq_false (show ¬ t = 0 by omega), eq_false (show ¬ t + 1 = 0 by omega), eq_true (show 1 ≤ t by omega), eq_true (show 1 ≤ t + 1 by omega), false_and, false_or, or_false, true_and]
      omega



private lemma aval (t : ℕ) : (a t : ℤ) =
    ∑ k ∈ Finset.range (2 * t + 1), (if state t ((k : ℤ) - t) then (2 : ℤ) ^ (2 * t - k) else 0) := by
  unfold a; push_cast; rfl

private lemma geometricParity (b : ℤ) (t p : ℕ) (hp : p ≤ 1) :
    (b ^ 2 - 1) * ∑ k ∈ Finset.range (2*t+1),
      (if k % 2 = p then b ^ (2*t-k) else 0) =
    b ^ (2*t+2-p) - b ^ p := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    interval_cases p <;> norm_num
  | succ t ih =>
    have shift : (∑ k ∈ Finset.range (2*t+1), if k % 2 = p then b^(2*(t+1)-k) else 0) =
        b^2 * ∑ k ∈ Finset.range (2*t+1), if k % 2 = p then b^(2*t-k) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have ht := Finset.mem_range.mp hk
      rw [show 2*(t+1)-k = 2*t-k+2 by omega, pow_add]
      split_ifs <;> ring
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, shift, show (2*t+1)%2=1 by omega,
      show (2*t+1+1)%2=0 by omega, show 2*(t+1)-(2*t+1)=1 by omega,
      show 2*(t+1)-(2*t+1+1)=0 by omega,
      show 2*(t+1)+2-p = (2*t+2-p)+2 by omega, pow_add]
    interval_cases p <;> norm_num at * <;> linear_combination b^2 * ih


private lemma geo2_1 (t : ℕ) : ((2 : ℤ) ^ 2 - 1) * ∑ k ∈ Finset.range (2 * t + 1),
    (if k % 2 = 1 then (2 : ℤ) ^ (2 * t - k) else 0) = (2 : ℤ) ^ (2 * t + 1) - (2 : ℤ) := by
  simpa only [show 2*t+2-1=2*t+1 by omega, pow_one] using geometricParity 2 t 1 (by decide)

private lemma wsumg (n : ℕ) (f g : ℕ → ℤ) (E : Finset ℕ)
    (hE : E ⊆ Finset.range n) (h : ∀ k < n, k ∉ E → f k = g k) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range n, g k + ∑ k ∈ E, (f k - g k) := by
  rw [Finset.sum_subset hE (fun k hk hkE => by rw [h k (Finset.mem_range.mp hk) hkE]; ring),
    Finset.sum_sub_distrib]
  ring

private lemma cc (t : ℕ) (ht : 1 ≤ t) :
    ((3 : ℤ) * (2 : ℤ) ^ 1) * (a t : ℤ) = ((2 : ℤ) ^ (2 * t + 1 + 1) - (2 : ℤ) ^ (1 + 1)) + (3 : ℤ) * (2 : ℤ) ^ (2 * t + 1) - (3 : ℤ) * (2 : ℤ) ^ (2 * t) := by
  have key := wsumg (2 * t + 1) (fun k => if state t ((k : ℤ) - t) then (2 : ℤ) ^ (2 * t - k) else 0)
    (fun k => if k % 2 = 1 then (2 : ℤ) ^ (2 * t - k) else 0) ({0, 1} : Finset ℕ)
    (by intro k hk; simp at hk ⊢ <;> omega)
    (by
      intro k hk hkE
      have hs : state t ((k : ℤ) - t) = true ↔ k % 2 = 1 := by
        rw [state_iff]; unfold live; simp at hkE; push_cast <;> omega
      by_cases hk2 : k % 2 = 1
      · simp [hs.mpr hk2, hk2]
      · have hf : state t ((k : ℤ) - t) = false := by
          rw [Bool.eq_false_iff]; intro hh; exact hk2 (hs.mp hh)
        simp [hf, hk2])
  rw [Finset.sum_insert (by simp <;> omega), Finset.sum_singleton] at key
  have h0 : state t (((0 : ℕ) : ℤ) - t) = true := by
    rw [state_iff]; unfold live; push_cast <;> omega
  have p0 : (0) % 2 = 0 := by omega
  have h1 : state t (((1 : ℕ) : ℤ) - t) = false := by
    rw [Bool.eq_false_iff]; intro hh; rw [state_iff] at hh; unfold live at hh; push_cast at hh <;> omega
  have p1 : (1) % 2 = 1 := by omega
  simp only [h0, p0, h1, p1, if_true, if_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff] at key
  have q0 : (2 : ℤ) ^ 1 * (2 : ℤ) ^ (2 * t - (0)) = (2 : ℤ) ^ (2 * t + 1) := by
    rw [← pow_add]; congr 1; omega
  have q1 : (2 : ℤ) ^ 1 * (2 : ℤ) ^ (2 * t - (1)) = (2 : ℤ) ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  have g := geo2_1 t
  rw [aval]
  linear_combination ((3 : ℤ) * (2 : ℤ) ^ 1) * key + (2 : ℤ) ^ 1 * g + (3 : ℤ) * q0 + (-3 : ℤ) * q1

lemma cf (t : ℕ) (ht : 1 ≤ t) : (a t : ℚ) = (7 * 2 ^ (2 * t) - 4) / 6 := by
  have h := cc t ht
  have hq : ((3 : ℚ) * 2 ^ 1) * (a t : ℚ) =
      ((2 : ℚ) ^ (2 * t + 1 + 1) - 2 ^ (1 + 1)) + 3 * 2 ^ (2 * t + 1) - 3 * 2 ^ (2 * t) := by
    exact_mod_cast h
  have e1 : (2 : ℚ) ^ (2 * t + 1 + 1) = 4 * 2 ^ (2 * t) := by ring
  have e2 : (2 : ℚ) ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by ring
  rw [e1, e2] at hq
  norm_num at hq
  linarith

lemma p4 (k : ℕ) : (4 : ℚ) ^ k = 2 ^ (2 * k) := by
  rw [pow_mul]; norm_num

lemma recurrence (n : ℕ) (hn : 2 < n) : (a n : ℚ) = 5 * a (n - 1) - 4 * a (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    cf (m + 3) (by omega), cf (m + 2) (by omega), cf (m + 1) (by omega)]
  ring

lemma yur1 (n : ℕ) (hn : 1 < n) : (a n : ℚ) = 4 * a (n - 1) + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, cf (m + 2) (by omega), cf (m + 1) (by omega)]
  ring

lemma yur2 (n : ℕ) (hn : 0 < n) : (a n : ℚ) = 2 * A020988 n - A020988 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, cf (m + 1) (by omega)]
  unfold A020988
  rw [p4, p4]
  ring

lemma yur3 (n : ℕ) (hn : 0 < n) : (a n : ℚ) = A020988 n + 2 ^ (2 * n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, cf (m + 1) (by omega)]
  unfold A020988
  rw [p4]
  ring

open PowerSeries

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by decide)
private lemma v1 : (a 1 : ℚ) = 4 := by exact_mod_cast (show a 1 = 4 by have h := cf 1 (by norm_num); norm_num at h; exact_mod_cast h)
private lemma v2 : (a 2 : ℚ) = 18 := by exact_mod_cast (show a 2 = 18 by have h := cf 2 (by norm_num); norm_num at h; exact_mod_cast h)

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 3) : ℚ) + (-5 : ℚ) * (a (m + 2) : ℚ) + (4 : ℚ) * (a (m + 1) : ℚ) = 0 := by
  have h := recurrence (m + 3) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 4 * X) : PowerSeries ℚ) = 1 - X + 2 * X ^ 2 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 - 4 * X) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-5 : ℚ) * (S * X ^ 1) + PowerSeries.C (4 : ℚ) * (S * X ^ 2) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 - X + 2 * X ^ 2 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (2 : ℚ) := by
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

theorem OMA.solution : type_of% @OMA.S_oeis_a266753.main :=
  ⟨recurrence, generating_function, yur1, yur2, yur3⟩
