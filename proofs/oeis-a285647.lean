import OMAStatements.S_oeis_a285647

/-! Colin Barker's conjectures for OEIS A285647 (Rule 73, dc, base 10). From stage 4 on the whole plane is
uniform: all cells OFF at even stages and all ON at odd stages. The stage-by-stage lemmas s0..s4 and the
induction `sk` are adapted from the merged proofs/oeis-a285649.lean (same rule; its `state` has the
neighbours in another order). -/

open OMA.S_oeis_a285647

namespace P285647

def N0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

def N1 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)

def N3 (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = -2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2) ∨
  (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)

instance (x y : ℤ) : Decidable (N0 x y) := by unfold N0; infer_instance
instance (x y : ℤ) : Decidable (N1 x y) := by unfold N1; infer_instance
instance (x y : ℤ) : Decidable (N3 x y) := by unfold N3; infer_instance

theorem step (t : ℕ) (x y : ℤ) : cell 73 (t + 1) x y = Nat.testBit 73
    ((cell 73 t x y).toNat + 2 * ((cell 73 t (x + 1) y).toNat + (cell 73 t (x - 1) y).toNat +
      (cell 73 t x (y + 1)).toNat + (cell 73 t x (y - 1)).toNat)) := rfl

theorem s0 (x y : ℤ) : cell 73 0 x y = if N0 x y then true else false := by
  show decide (x = 0 ∧ y = 0) = _
  unfold N0
  split_ifs with h <;> simp [h]

theorem s1 (x y : ℤ) : cell 73 1 x y = if N1 x y then false else true := by
  rw [step, s0, s0, s0, s0, s0]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N0 x y := by unfold N0; omega
    have g1 : ¬ N0 (x - 1) y := by unfold N0; omega
    have g2 : ¬ N0 (x + 1) y := by unfold N0; omega
    have g3 : ¬ N0 x (y - 1) := by unfold N0; omega
    have g4 : ¬ N0 x (y + 1) := by unfold N0; omega
    have g5 : ¬ N1 x y := by unfold N1; omega
    simp only [g0, g1, g2, g3, g4, g5, if_false]
    decide
  · have hx1 : -3 ≤ x := by omega
    have hx2 : x ≤ 3 := by omega
    have hy1 : -3 ≤ y := by omega
    have hy2 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s2 (x y : ℤ) : cell 73 2 x y = if N1 x y then true else false := by
  rw [step, s1, s1, s1, s1, s1]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N1 x y := by unfold N1; omega
    have g1 : ¬ N1 (x - 1) y := by unfold N1; omega
    have g2 : ¬ N1 (x + 1) y := by unfold N1; omega
    have g3 : ¬ N1 x (y - 1) := by unfold N1; omega
    have g4 : ¬ N1 x (y + 1) := by unfold N1; omega
    simp only [g0, g1, g2, g3, g4, if_false]
    decide
  · have hx1 : -3 ≤ x := by omega
    have hx2 : x ≤ 3 := by omega
    have hy1 : -3 ≤ y := by omega
    have hy2 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s3 (x y : ℤ) : cell 73 3 x y = if N3 x y then false else true := by
  rw [step, s2, s2, s2, s2, s2]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N1 x y := by unfold N1; omega
    have g1 : ¬ N1 (x - 1) y := by unfold N1; omega
    have g2 : ¬ N1 (x + 1) y := by unfold N1; omega
    have g3 : ¬ N1 x (y - 1) := by unfold N1; omega
    have g4 : ¬ N1 x (y + 1) := by unfold N1; omega
    have g5 : ¬ N3 x y := by unfold N3; omega
    simp only [g0, g1, g2, g3, g4, g5, if_false]
    decide
  · have hx1 : -3 ≤ x := by omega
    have hx2 : x ≤ 3 := by omega
    have hy1 : -3 ≤ y := by omega
    have hy2 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem s4 (x y : ℤ) : cell 73 4 x y = false := by
  rw [step, s3, s3, s3, s3, s3]
  by_cases hf : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y
  · have g0 : ¬ N3 x y := by unfold N3; omega
    have g1 : ¬ N3 (x - 1) y := by unfold N3; omega
    have g2 : ¬ N3 (x + 1) y := by unfold N3; omega
    have g3 : ¬ N3 x (y - 1) := by unfold N3; omega
    have g4 : ¬ N3 x (y + 1) := by unfold N3; omega
    simp only [g0, g1, g2, g3, g4, if_false]
    decide
  · have hx1 : -3 ≤ x := by omega
    have hx2 : x ≤ 3 := by omega
    have hy1 : -3 ≤ y := by omega
    have hy2 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

theorem sk (k : ℕ) : (∀ x y, cell 73 (4 + 2 * k) x y = false) ∧
    (∀ x y, cell 73 (4 + 2 * k + 1) x y = true) := by
  induction k with
  | zero =>
    refine ⟨fun x y => s4 x y, fun x y => ?_⟩
    rw [step]; simp only [s4]; decide
  | succ k ih =>
    have h1 : ∀ x y, cell 73 (4 + 2 * (k + 1)) x y = false := by
      intro x y
      rw [show 4 + 2 * (k + 1) = (4 + 2 * k + 1) + 1 by ring, step]
      simp only [ih.2]; decide
    refine ⟨h1, fun x y => ?_⟩
    rw [step]; simp only [h1]; decide

theorem st (n : ℕ) (hn : 4 ≤ n) (x y : ℤ) : cell 73 n x y = decide (n % 2 = 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 4 + 2 * k ∨ n = 4 + 2 * k + 1 := ⟨(n - 4) / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [(sk k).1]; exact (decide_eq_false (by omega)).symm
  · rw [(sk k).2]; exact (decide_eq_true (by omega)).symm

theorem geo10 (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), (10 : ℤ) ^ (n - i) = 10 ^ (n + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun i => (10 : ℤ) ^ i) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  have := geom_sum_mul (10 : ℤ) (n + 1)
  linarith

theorem ha (n : ℕ) (hn : 4 ≤ n) : 9 * a n = if n % 2 = 0 then 0 else 10 ^ (n + 1) - 1 := by
  unfold a
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h]
    have hz : ∀ k ∈ Finset.range (n + 1), (if cell 73 n ((n : ℤ) - k) ((n : ℤ) - k) then (10 : ℤ) ^ (n - k) else 0) = 0 := by
      intro k _
      rw [st n hn]
      simp [h]
    rw [Finset.sum_eq_zero hz]
    simp
  · rw [if_neg (by omega)]
    have ho : ∀ k ∈ Finset.range (n + 1), (if cell 73 n ((n : ℤ) - k) ((n : ℤ) - k) then (10 : ℤ) ^ (n - k) else 0) = (10 : ℤ) ^ (n - k) := by
      intro k _
      rw [st n hn]
      simp [h]
    rw [Finset.sum_congr rfl ho]
    exact geo10 n

theorem even_q (n : ℕ) (h3 : 3 < n) (he : Even n) : (a n : ℚ) = 0 := by
  have h := ha n (by omega)
  rw [if_pos (Nat.even_iff.mp he)] at h
  have : a n = 0 := by omega
  exact_mod_cast this

theorem odd_q (n : ℕ) (h3 : 3 < n) (ho : Odd n) : (a n : ℚ) = (10 ^ (n + 1) - 1) / 9 := by
  have h := ha n (by omega)
  rw [if_neg (by have := Nat.odd_iff.mp ho; omega)] at h
  have hq : (9 * a n : ℚ) = 10 ^ (n + 1) - 1 := by exact_mod_cast h
  linarith

theorem recurrence (n : ℕ) (hn : 7 < n) : (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 4 = m + 4 by omega]
  have h0 := ha (m + 8) (by omega)
  have h2 := ha (m + 6) (by omega)
  have h4 := ha (m + 4) (by omega)
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [if_pos (by omega)] at h0 h2 h4
    have e0 : a (m + 8) = 0 := by omega
    have e2 : a (m + 6) = 0 := by omega
    have e4 : a (m + 4) = 0 := by omega
    rw [e0, e2, e4]
    norm_num
  · rw [if_neg (by omega)] at h0 h2 h4
    have q0 : (9 * a (m + 8) : ℚ) = 10 ^ (m + 8 + 1) - 1 := by exact_mod_cast h0
    have q2 : (9 * a (m + 6) : ℚ) = 10 ^ (m + 6 + 1) - 1 := by exact_mod_cast h2
    have q4 : (9 * a (m + 4) : ℚ) = 10 ^ (m + 4 + 1) - 1 := by exact_mod_cast h4
    linear_combination (q0 - 101 * q2 + 100 * q4) / 9

open PowerSeries

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by decide)
private lemma v1 : (a 1 : ℚ) = 10 := by exact_mod_cast (show a 1 = 10 by decide)
private lemma v2 : (a 2 : ℚ) = 1 := by exact_mod_cast (show a 2 = 1 by decide)
private lemma v3 : (a 3 : ℚ) = 1100 := by exact_mod_cast (show a 3 = 1100 by decide)
private lemma v4 : (a 4 : ℚ) = 0 := by exact_mod_cast (show a 4 = 0 by have h := ha 4 (by norm_num); norm_num at h; omega)
private lemma v5 : (a 5 : ℚ) = 111111 := by exact_mod_cast (show a 5 = 111111 by have h := ha 5 (by norm_num); norm_num at h; omega)
private lemma v6 : (a 6 : ℚ) = 0 := by exact_mod_cast (show a 6 = 0 by have h := ha 6 (by norm_num); norm_num at h; omega)
private lemma v7 : (a 7 : ℚ) = 11111111 := by exact_mod_cast (show a 7 = 11111111 by have h := ha 7 (by norm_num); norm_num at h; omega)

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 8) : ℚ) + (-101 : ℚ) * (a (m + 6) : ℚ) + (100 : ℚ) * (a (m + 4) : ℚ) = 0 := by
  have h := recurrence (m + 8) (by omega)
  rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 4 = m + 4 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = 1 + 10 * X - 100 * X ^ 2 + 90 * X ^ 3 - X ^ 4 + 1011 * X ^ 5 + 100 * X ^ 6 - 1100 * X ^ 7 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-101 : ℚ) * (S * X ^ 2) + PowerSeries.C (100 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 10 * X - 100 * X ^ 2 + 90 * X ^ 3 - X ^ 4 + 1011 * X ^ 5 + 100 * X ^ 6 - 1100 * X ^ 7 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (10 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (-100 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (90 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (1011 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (100 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (-1100 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr := recD m
    simp
    linarith

end P285647

theorem OMA.solution : type_of% @OMA.S_oeis_a285647.main :=
  ⟨P285647.generating_function, P285647.even_q, P285647.odd_q, P285647.recurrence⟩
