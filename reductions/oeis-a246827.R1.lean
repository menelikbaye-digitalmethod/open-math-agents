import OMAStatements.S_oeis_a246827
import Mathlib

namespace OMA.R_oeis_a246827_R1

open OMA.S_oeis_a246827
open ArithmeticFunction

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ x : ℕ, 0 < x ∧
    (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → 3 * 7 * 31 * 127 ∣ n → ∃ x : ℕ, 0 < x ∧
    (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

lemma perfect_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (hs : sigma 1 m = 2 * m) :
    (sigma 1 (m * n) : ℚ) / ((m * n : ℕ) : ℚ) = 2 * (sigma 1 n : ℚ) / n := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

lemma s6 : sigma 1 6 = 2 * 6 := by decide
lemma s28 : sigma 1 28 = 2 * 28 := by decide
lemma s496 : sigma 1 496 = 2 * 496 := by
  rw [show (496 : ℕ) = 16 * 31 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  decide
lemma s8128 : sigma 1 8128 = 2 * 8128 := by
  rw [show (8128 : ℕ) = 64 * 127 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  decide

lemma cop (q k n : ℕ) (hq : q.Prime) (hn : Odd n) (hqn : ¬ q ∣ n) :
    Nat.Coprime (2 ^ k * q) n := by
  apply Nat.Coprime.mul
  · apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rcases hn with ⟨t, rfl⟩; omega)
  · exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hqn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246827.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  have key : ∀ m k q : ℕ, m = 2 ^ k * q → q.Prime → ¬ q ∣ n → sigma 1 m = 2 * m →
      ∃ x : ℕ, 0 < x ∧ (sigma 1 x : ℚ) / x = 2 * (sigma 1 n : ℚ) / n := by
    intro m k q hm hq hqn hs
    have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by positivity) hq.pos
    refine ⟨m * n, Nat.mul_pos hm0 hn, ?_⟩
    exact perfect_mul m n hm0 hn (hm ▸ cop q k n hq ho hqn) hs
  by_cases d3 : 3 ∣ n
  · by_cases d7 : 7 ∣ n
    · by_cases d31 : 31 ∣ n
      · by_cases d127 : 127 ∣ n
        · apply h2 n hn ho
          have c1 : Nat.Coprime (3 * 7 * 31) 127 := by norm_num
          have c2 : Nat.Coprime (3 * 7) 31 := by norm_num
          have c3 : Nat.Coprime 3 7 := by norm_num
          exact c1.mul_dvd_of_dvd_of_dvd (c2.mul_dvd_of_dvd_of_dvd
            (c3.mul_dvd_of_dvd_of_dvd d3 d7) d31) d127
        · exact key 8128 6 127 (by norm_num) (by norm_num) d127 s8128
      · exact key 496 4 31 (by norm_num) (by norm_num) d31 s496
    · exact key 28 2 7 (by norm_num) (by norm_num) d7 s28
  · exact key 6 1 3 (by norm_num) (by norm_num) d3 s6


end OMA.R_oeis_a246827_R1
