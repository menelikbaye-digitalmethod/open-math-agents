import OMAStatements.S_oeis_a266660
import Mathlib

namespace OMA.S_oeis_a266660

open PowerSeries

lemma boolStep : ∀ (bg a b c d : Bool), (a && b) = false → (a && c) = false → (a && d) = false →
    (b && c) = false → (b && d) = false → (c && d) = false →
    rule (bg != (c || d)) (bg != (b || c)) (bg != (a || b)) = ((!bg) != (c || d)) := by
  decide

lemma step (n : ℕ) (bg : Bool) (p : ℤ)
    (h : ∀ j, row n j = (bg != decide (j = p ∨ j = p + 1))) :
    ∀ j, row (n + 1) j = ((!bg) != decide (j = p + 1 ∨ j = p + 2)) := by
  intro j
  simp only [row, h]
  have fA : decide (j - 1 = p ∨ j - 1 = p + 1) = (decide (j = p + 1) || decide (j = p + 2)) := by
    simp only [Bool.decide_or]; apply congrArg₂ <;> (apply decide_eq_decide.2; omega)
  have fB : decide (j = p ∨ j = p + 1) = (decide (j = p) || decide (j = p + 1)) := by
    simp only [Bool.decide_or]
  have fC : decide (j + 1 = p ∨ j + 1 = p + 1) = (decide (j = p - 1) || decide (j = p)) := by
    simp only [Bool.decide_or]; apply congrArg₂ <;> (apply decide_eq_decide.2; omega)
  have fD : decide (j = p + 1 ∨ j = p + 2) = (decide (j = p + 1) || decide (j = p + 2)) := by
    simp only [Bool.decide_or]
  rw [fA, fB, fC, fD]
  apply boolStep <;> simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega

lemma r1 : ∀ x y z : Bool, (x && y) = false → (x && z) = false → (y && z) = false →
    rule x y z = !x := by decide

lemma r2 : ∀ x y z : Bool, (x && y) = false → (x && z) = false → (y && z) = false →
    rule (!x) (!y) (!z) = (x || y) := by decide

lemma row1 (j : ℤ) : row 1 j = !decide (j = 1) := by
  simp only [row]
  have e1 : decide (j - 1 = 0) = decide (j = 1) := decide_eq_decide.2 (by omega)
  have e2 : decide (j + 1 = 0) = decide (j = -1) := decide_eq_decide.2 (by omega)
  rw [e1, e2]
  apply r1 <;> simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega

lemma row2 (j : ℤ) : row 2 j = (false != decide (j = 1 ∨ j = 2)) := by
  rw [show row 2 j = rule (row 1 (j - 1)) (row 1 j) (row 1 (j + 1)) from rfl, row1, row1, row1]
  have e1 : decide (j - 1 = 1) = decide (j = 2) := decide_eq_decide.2 (by omega)
  have e2 : decide (j + 1 = 1) = decide (j = 0) := decide_eq_decide.2 (by omega)
  rw [e1, e2]
  rw [r2 (decide (j = 2)) (decide (j = 1)) (decide (j = 0))]
  · simp [Bool.decide_or, Bool.or_comm]
  all_goals simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

lemma inv : ∀ n : ℕ, ∀ j : ℤ, row (n + 2) j =
    (decide (n % 2 = 1) != decide (j = (n : ℤ) + 1 ∨ j = (n : ℤ) + 2)) := by
  intro n
  induction n with
  | zero => intro j; simpa using row2 j
  | succ n ih =>
    intro j
    have := step (n + 2) (decide (n % 2 = 1)) ((n : ℤ) + 1) ih j
    have e : (!decide (n % 2 = 1)) = decide ((n + 1) % 2 = 1) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
    rw [e] at this
    rw [this]
    push_cast
    simp only [add_assoc]

lemma a_form (m : ℕ) : a (m + 2) = ∑ k ∈ Finset.range (2 * m + 5),
    if (decide (m % 2 = 1) != decide (k = 1 ∨ k = 0)) = true then 10 ^ k else 0 := by
  unfold a
  apply Finset.sum_congr (by congr 1)
  intro k hk
  rw [inv m]
  have : decide (((m + 2 : ℕ) : ℤ) - k = (m : ℤ) + 1 ∨ ((m + 2 : ℕ) : ℤ) - k = (m : ℤ) + 2) =
      decide (k = 1 ∨ k = 0) := by
    apply decide_eq_decide.2; push_cast; omega
  rw [this]

lemma a_even (m : ℕ) (h : m % 2 = 0) : a (m + 2) = 11 := by
  rw [a_form]
  have h' : ¬ (m % 2 = 1) := by omega
  have e : 2 * m + 5 = (2 * m + 3) + 1 + 1 := by ring
  rw [e, Finset.sum_range_succ, Finset.sum_range_succ']
  simp [h']

lemma a_odd (m : ℕ) (h : m % 2 = 1) : (a (m + 2) : ℚ) = (10 * 100 ^ (m + 2) - 100) / 9 := by
  rw [a_form]
  have e : 2 * m + 5 = (2 * m + 3) + 1 + 1 := by ring
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [h]
  have g : ∀ N : ℕ, ((∑ k ∈ Finset.range N, (10 : ℚ) ^ (k + 1 + 1)) = 100 * ((10 ^ N - 1) / 9)) := by
    intro N
    have := geom_sum_eq (show (10 : ℚ) ≠ 1 by norm_num) N
    rw [show (∑ k ∈ Finset.range N, (10 : ℚ) ^ (k + 1 + 1)) = 100 * ∑ k ∈ Finset.range N, (10 : ℚ) ^ k by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, this]
    norm_num
  rw [g]
  have : (100 : ℚ) ^ (m + 2) = 10 ^ (2 * m + 4) := by
    rw [show (100 : ℚ) = 10 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [this]
  ring

lemma a_vals : a 0 = 1 ∧ a 1 = 110 ∧ a 2 = 11 ∧ a 3 = 1111100 ∧ a 4 = 11 ∧ a 5 = 11111111100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma a_closed (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (199 * (-1) ^ n + 10 ^ (2 * n + 1) - (-1) ^ n * 10 ^ (2 * n + 1) - 1) / 18 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases Nat.even_or_odd m with hm | hm
  · have h0 : m % 2 = 0 := Nat.even_iff.1 hm
    have : Even (m + 2) := by rw [Nat.even_add]; simp [hm]
    rw [a_even m h0, this.neg_one_pow]; push_cast; ring
  · have h1 : m % 2 = 1 := Nat.odd_iff.1 hm
    have : Odd (m + 2) := by rw [Nat.odd_add]; simp [hm]
    rw [a_odd m h1, this.neg_one_pow]
    have : (10 : ℚ) ^ (2 * (m + 2) + 1) = 10 * 100 ^ (m + 2) := by
      rw [pow_succ, pow_mul, show ((10 : ℚ) ^ 2) = 100 by norm_num]; ring
    rw [this]; ring

lemma a_rec (m : ℕ) : (a (m + 6) : ℤ) = 10001 * a (m + 4) - 10000 * a (m + 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h2 : (m + 2) % 2 = 0 := by omega
    have h4 : (m + 4) % 2 = 0 := by omega
    rw [show m + 6 = (m + 4) + 2 from rfl, a_even _ h4, show m + 4 = (m + 2) + 2 from rfl,
      a_even _ h2, a_even _ h]
    norm_num
  · have h2 : (m + 2) % 2 = 1 := by omega
    have h4 : (m + 4) % 2 = 1 := by omega
    have e1 : (a (m + 6) : ℚ) = (10 * 100 ^ (m + 6) - 100) / 9 := a_odd (m + 4) h4
    have e2 : (a (m + 4) : ℚ) = (10 * 100 ^ (m + 4) - 100) / 9 := a_odd (m + 2) h2
    have e3 := a_odd m h
    have : (a (m + 6) : ℚ) = 10001 * a (m + 4) - 10000 * a (m + 2) := by
      rw [e1, e2, e3]; ring
    exact_mod_cast this

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X))) =
      PowerSeries.coeff n (1 + 110 * X - 9990 * X ^ 2 + 10990 * X ^ 3 - 100000 * X ^ 4 + 100000 * X ^ 5 : ℤ⟦X⟧) := by
  have e : ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) : ℤ⟦X⟧) = C 1 - C 10001 * X ^ 2 + C 10000 * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (1 + 110 * X - 9990 * X ^ 2 + 10990 * X ^ 3 - 100000 * X ^ 4 + 100000 * X ^ 5 : ℤ⟦X⟧) =
      C 1 + C 110 * X ^ 1 - C 9990 * X ^ 2 + C 10990 * X ^ 3 - C 100000 * X ^ 4 + C 100000 * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  rw [e, e2, mul_comm]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, one_mul, map_one,
    PowerSeries.coeff_one]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
  by_cases hn : n < 6
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := a_rec m
    simp
    linarith

end OMA.S_oeis_a266660

theorem OMA.solution : type_of% @OMA.S_oeis_a266660.main := by
  refine ⟨fun n hn => OMA.S_oeis_a266660.a_closed n hn, fun n hn => ?_,
    PowerSeries.ext OMA.S_oeis_a266660.coeff_eq, fun n hn hodd => ?_, fun n hn heven => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simpa using OMA.S_oeis_a266660.a_rec m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact OMA.S_oeis_a266660.a_odd m (Nat.odd_iff.1 (by simpa [Nat.odd_add] using hodd))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact OMA.S_oeis_a266660.a_even m (Nat.even_iff.1 (by simpa [Nat.even_add] using heven))
