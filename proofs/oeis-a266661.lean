import OMAStatements.S_oeis_a266661
import Mathlib

namespace A266661
open OMA.S_oeis_a266661 PowerSeries

lemma rule_iff (l c r : Bool) : rule l c r = true ↔ (¬ l = true ∨ (¬ c = true ∧ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma s0 (i : ℤ) : row 0 i = true ↔ i = 0 := by simp [row]

lemma s1 (i : ℤ) : row 1 i = true ↔ i ≠ 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, row, rule_iff]; simp only [s0]; omega

lemma s2 (i : ℤ) : row 2 i = true ↔ i = 1 ∨ i = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, row, rule_iff]; simp only [s1]; omega

lemma state (t : ℕ) (ht : 2 ≤ t) : ∀ i : ℤ,
    row t i = true ↔ ((t % 2 = 0) ↔ (i = (t : ℤ) - 1 ∨ i = t)) := by
  induction t, ht using Nat.le_induction with
  | base => intro i; rw [s2]; omega
  | succ t ht ih =>
    intro i; rw [row, rule_iff]; simp only [ih]; push_cast; omega

lemma geom2 (m : ℕ) : ∑ e ∈ Finset.range m, (2 : ℤ) ^ e = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

lemma a_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) : ((a n : ℕ) : ℤ) = 3 := by
  unfold a; push_cast
  have val : ∀ e : ℕ, (if row n ((n : ℤ) - e) = true then (2 : ℤ) ^ e else 0) =
      (if e = 0 then (1 : ℤ) else 0) + (if e = 1 then 2 else 0) := by
    intro e; rcases e with _ | _ | e <;> simp [state n hn, he] <;> omega
  simp [val, Finset.sum_add_distrib, show 1 < 2 * n + 1 by omega]

lemma a_odd (n : ℕ) (hn : 2 ≤ n) (ho : n % 2 = 1) : ((a n : ℕ) : ℤ) = 2 ^ (2 * n + 1) - 4 := by
  unfold a; push_cast
  have val : ∀ e : ℕ, (if row n ((n : ℤ) - e) = true then (2 : ℤ) ^ e else 0) =
      2 ^ e - (if e = 0 then (1 : ℤ) else 0) - (if e = 1 then 2 else 0) := by
    intro e; rcases e with _ | _ | e <;> simp [state n hn, ho] <;> omega
  simp [val, Finset.sum_sub_distrib, geom2, show 1 < 2 * n + 1 by omega]; ring

lemma a_rec (m : ℕ) : ((a (m + 6) : ℕ) : ℤ) = 17 * a (m + 4) - 16 * a (m + 2) := by
  rcases Nat.even_or_odd m with h | h
  · have := Nat.even_iff.mp h
    rw [a_even (m + 6) (by omega) (by omega), a_even (m + 4) (by omega) (by omega),
      a_even (m + 2) (by omega) (by omega)]; norm_num
  · have := Nat.odd_iff.mp h
    rw [a_odd (m + 6) (by omega) (by omega), a_odd (m + 4) (by omega) (by omega),
      a_odd (m + 2) (by omega) (by omega)]; ring

lemma coeff_term (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A266661

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a266661 A266661 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266661.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with h | h
    · have h' : ((a n : ℕ) : ℚ) = 3 := by exact_mod_cast a_even n (by omega) (Nat.even_iff.mp h)
      rw [h', h.neg_one_pow]; ring
    · have h' : ((a n : ℕ) : ℚ) = 2 ^ (2 * n + 1) - 4 := by
        exact_mod_cast a_odd n (by omega) (Nat.odd_iff.mp h)
      rw [h', h.neg_one_pow]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simpa [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega] using a_rec m
  · have hD : ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) : PowerSeries ℤ) =
        C 1 * X ^ 0 + C (-17) * X ^ 2 + C 16 * X ^ 4 := by simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + 6 * X - 14 * X ^ 2 + 22 * X ^ 3 - 32 * X ^ 4 + 32 * X ^ 5 : PowerSeries ℤ) =
        C 1 * X ^ 0 + C 6 * X ^ 1 + C (-14) * X ^ 2 + C 22 * X ^ 3 + C (-32) * X ^ 4 + C 32 * X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have h0 : a 0 = 1 := by decide
    have h1 : a 1 = 6 := by decide
    have h2 := a_even 2 (by omega) rfl
    have h3 := a_odd 3 (by omega) rfl
    have h4 := a_even 4 (by omega) rfl
    have h5 := a_odd 5 (by omega) rfl
    rw [hD, hN]; ext n
    simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · simp [h0]
    · simp [h0, h1]
    · simp [h0, h2]
    · simp [h1, h3]
    · simp [h0, h2, h4]
    · simp [h1, h3, h5]
    · have := a_rec n; simp; linarith
  · intro n hn ho
    rw [a_odd n (by omega) (Nat.odd_iff.mp ho), pow_succ, pow_mul]; norm_num; ring
  · intro n hn he
    exact_mod_cast a_even n (by omega) (Nat.even_iff.mp he)
