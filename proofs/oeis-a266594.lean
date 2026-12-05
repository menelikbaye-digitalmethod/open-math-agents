import OMAStatements.S_oeis_a266594
open Finset

/-!
# OEIS A266594: total ON cells of Rule 37

From stage 2 on, even stages have 3 ON cells (`-1, 0, 1`) and odd stages `k` have `2k - 4` ON
cells (all of `-k..k` outside `-2..2`).
-/

namespace OMA.S_oeis_a266594

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 37 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    (l = true ↔ r = true) ∧ ¬(l = true ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma r1_iff (x : ℤ) : state 37 1 x = true ↔ x ≠ -1 ∧ x ≠ 1 := by
  simp only [state, step, bit_iff, decide_eq_true_eq]; omega

lemma state_iff (t : ℕ) : ∀ x : ℤ, state 37 (t + 2) x = true ↔
    t % 2 = 0 ∧ -1 ≤ x ∧ x ≤ 1 ∨ t % 2 = 1 ∧ (x < -2 ∨ 2 < x) := by
  induction t with
  | zero => intro x; show state 37 2 x = true ↔ _; rw [state, step, bit_iff, r1_iff, r1_iff, r1_iff]; omega
  | succ t ih => intro x; rw [state, step, bit_iff]; simp only [ih]; omega

lemma rc0 : rowCount (state 37 0) 0 = 1 := by
  unfold rowCount
  rw [(_ : filter _ _ = ({0} : Finset ℤ))]; · rfl
  ext x; simp only [mem_filter, mem_Icc, mem_singleton, state, decide_eq_true_eq]; omega

lemma rc1 : rowCount (state 37 1) 1 = 1 := by
  unfold rowCount
  rw [(_ : filter _ _ = ({0} : Finset ℤ))]; · rfl
  ext x; simp only [mem_filter, mem_Icc, mem_singleton, r1_iff]; omega

lemma rc_even (m : ℕ) : rowCount (state 37 (2 * m + 2)) (2 * m + 2) = 3 := by
  unfold rowCount
  rw [(_ : filter _ _ = Icc (-1) 1), Int.card_Icc]; · rfl
  ext x; rw [mem_filter, state_iff (2 * m), mem_Icc, mem_Icc]; push_cast; omega

lemma rc_odd (m : ℕ) : rowCount (state 37 (2 * m + 3)) (2 * m + 3) = 4 * m + 2 := by
  unfold rowCount
  let S := Icc (-((2 * m + 3 : ℕ) : ℤ)) ((2 * m + 3 : ℕ) : ℤ)
  rw [(_ : filter _ _ = S \ Icc (-2) 2)]
  · have h := card_sdiff_add_card_eq_card
      (show Icc (-2 : ℤ) 2 ⊆ S from Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
    have hS : S.card = 4 * m + 7 := by
      dsimp [S]; rw [Int.card_Icc]; omega
    have h2 : (Icc (-2 : ℤ) 2).card = 5 := by decide
    rw [hS, h2] at h; omega
  · ext x; simp only [S, mem_filter, state_iff (2 * m + 1), mem_sdiff, mem_Icc]
    push_cast; omega

lemma a_cf (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = ((n : ℚ) ^ 2 - (-1) ^ n * ((n : ℚ) - 3) + 5) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => unfold a; rw [sum_range_succ, sum_range_one, rc0, rc1]; norm_num
  | succ n hn ih =>
    have hs : (a (n + 1) : ℚ) = a n + rowCount (state 37 (n + 1)) (n + 1) := by
      unfold a; rw [sum_range_succ]; push_cast; ring
    rw [hs, ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have odd1 : Odd (j + 1 + (j + 1) + 1) := ⟨j + 1, by ring⟩
      have ev0 : Even (j + 1 + (j + 1)) := ⟨j + 1, rfl⟩
      rw [odd1.neg_one_pow, ev0.neg_one_pow]
      rw [show j + 1 + (j + 1) + 1 = 2 * j + 3 by ring, rc_odd j]
      push_cast; ring
    · have ev1 : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      have od0 : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [ev1.neg_one_pow, od0.neg_one_pow, show 2 * m + 1 + 1 = 2 * m + 2 from rfl, rc_even m]
      push_cast; ring

end OMA.S_oeis_a266594

open OMA.S_oeis_a266594 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266594.main := by
  have a0 : a 0 = 1 := by unfold a; rw [sum_range_one, rc0]
  have P : ∀ n, 5 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) :=
    fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have q : (a (m + 6) : ℚ) = a (m + 5) + 2 * a (m + 4) - 2 * a (m + 3) - a (m + 2) + a (m + 1) := by
        rw [a_cf (m + 6) (by omega), a_cf (m + 5) (by omega), a_cf (m + 4) (by omega),
          a_cf (m + 3) (by omega), a_cf (m + 2) (by omega), a_cf (m + 1) (by omega)]
        simp only [pow_add]; push_cast; ring
      show (a (m + 6) : ℤ) = a (m + 5) + 2 * a (m + 4) - 2 * a (m + 3) - a (m + 2) + a (m + 1)
      exact_mod_cast q
  refine ⟨fun n hn => a_cf n hn, P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) ^ 3 * (1 + X) ^ 2) =
      B - B * X ^ 1 - C 2 * (B * X ^ 2) + C 2 * (B * X ^ 3) + B * X ^ 4 - B * X ^ 5 :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) ^ 3 * (1 + X) ^ 2) = 1 + X + X ^ 2 - 2 * X ^ 4 + 3 * X ^ 5 := by
    rw [e, show (1 + X + X ^ 2 - 2 * X ^ 4 + 3 * X ^ 5 : ℚ⟦X⟧) =
      1 + X ^ 1 + X ^ 2 - C 2 * X ^ 4 + C 3 * X ^ 5 by simp only [map_ofNat]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 5 n with h | h
    · have q : (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
        exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have v (k : ℕ) (hk : 1 ≤ k) := a_cf k hk
      interval_cases n <;> norm_num [a0, v 1 le_rfl, v 2 (by decide), v 3 (by decide),
        v 4 (by decide), v 5 (by decide)]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
