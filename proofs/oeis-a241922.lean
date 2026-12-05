import OMAStatements.S_oeis_a241922
import Mathlib

open OMA.S_oeis_a241922
open scoped ArithmeticFunction.Omega

namespace OMA.P_oeis_a241922

lemma sq_ne_two (k : ℕ) : k ^ 2 ≠ 2 := by
  intro h
  rcases Nat.lt_or_ge k 2 with h1 | h1
  · interval_cases k <;> simp at h
  · nlinarith

lemma lt_sq (m : ℕ) (hm : 2 ≤ m) : m < m ^ 2 := by nlinarith

lemma nat_sq_sub_sq (m k : ℕ) (hk : k ≤ m) : m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have : (k + d) ^ 2 = k ^ 2 + d * (k + d + k) := by ring
  rw [this, Nat.add_sub_cancel_left]

lemma charac (m : ℕ) (hm : 2 ≤ m) :
    (∃ k, k < m ^ 2 ∧ Ω (m ^ 2 - k ^ 2) = 2) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∨ Nat.IsSemiprime (2 * m - 1) := by
  constructor
  · rintro ⟨k, -, hk⟩
    have hkm : k < m := by
      by_contra hc
      push Not at hc
      have : m ^ 2 - k ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left hc 2)
      rw [this] at hk
      simp at hk
    rw [nat_sq_sub_sq m k hkm.le] at hk
    have h1 : m - k ≠ 0 := by omega
    have h2 : m + k ≠ 0 := by omega
    rw [ArithmeticFunction.cardFactors_mul h1 h2] at hk
    rcases Nat.lt_or_ge (m - k) 2 with hlt | hge
    · right
      have hmk : m - k = 1 := by omega
      rw [hmk, ArithmeticFunction.cardFactors_one, zero_add] at hk
      have : m + k = 2 * m - 1 := by omega
      rw [this] at hk
      exact ⟨by omega, hk⟩
    · left
      have hA : Ω (m - k) ≠ 0 := by
        rw [Ne, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]; omega
      have hB : Ω (m + k) ≠ 0 := by
        rw [Ne, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]; omega
      have hA1 : Ω (m - k) = 1 := by omega
      have hB1 : Ω (m + k) = 1 := by omega
      refine ⟨m - k, m + k, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hA1,
        ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hB1, by omega⟩
  · rintro (⟨p, q, hp, hq, hpq⟩ | ⟨-, h⟩)
    · wlog hle : p ≤ q generalizing p q
      · exact this q p hq hp (by omega) (by omega)
      refine ⟨m - p, by have := lt_sq m hm; omega, ?_⟩
      have hpm : p ≤ m := by omega
      rw [nat_sq_sub_sq m (m - p) (by omega)]
      have e1 : m - (m - p) = p := by omega
      have e2 : m + (m - p) = q := by omega
      rw [e1, e2, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
    · refine ⟨m - 1, by have := lt_sq m hm; omega, ?_⟩
      rw [nat_sq_sub_sq m (m - 1) (by omega)]
      have e1 : m - (m - 1) = 1 := by omega
      have e2 : m + (m - 1) = 2 * m - 1 := by omega
      rw [e1, e2, one_mul]
      exact h

lemma a_ne_two (n : ℕ) : a n ≠ 2 ↔ ∃ k, k < n ∧ Ω (n - k ^ 2) = 2 := by
  unfold a
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => sq_ne_two _⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

end OMA.P_oeis_a241922

open OMA.P_oeis_a241922 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241922.main := by
  intro m hm
  refine ⟨(a_ne_two _).trans (charac m hm), ?_⟩
  intro p q hp hq hle hpq
  have hk : (q - p) / 2 = m - p := by omega
  have hP : (m - p) < m ^ 2 ∧ Ω (m ^ 2 - (m - p) ^ 2) = 2 := by
    refine ⟨by have := lt_sq m hm; omega, ?_⟩
    rw [nat_sq_sub_sq m (m - p) (by omega)]
    have e1 : m - (m - p) = p := by omega
    have e2 : m + (m - p) = q := by omega
    rw [e1, e2, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
  have h : ∃ k, k < m ^ 2 ∧ Ω (m ^ 2 - k ^ 2) = 2 := ⟨_, hP⟩
  unfold a
  rw [dif_pos h, hk]
  exact Nat.pow_le_pow_left (Nat.find_min' h hP) 2

