import OMAStatements.S_oeis_a326478
import Mathlib

/-!
# A326478: `a(2n) = [x^n] x (2 / (x - 1)^2 - 1)` for `n ≥ 1`

Both sides equal `1` for `n = 1` and `2n` for `n ≥ 2`.
* Left side. For `n ≥ 2` the index `2n - 1 ≥ 3` is odd, so `B(2n - 1) = 0`, both denominators are
  `1`, and `a(2n) = 2n`. For `n = 1`, `B(1) = -1/2`, so `a(2) = 2 · den(-1) / den(-1/2) = 1`.
* Right side. `((x - 1)^2)⁻¹ = (1 - x)^(-2) = ∑ (k + 1) x^k`, so the coefficient of `x^n` in
  `x (2 (x - 1)^(-2) - 1)` is `2n - [n = 1]`.
-/

namespace OMA.P326478

open OMA.S_oeis_a326478 PowerSeries

lemma inv_sq : ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ = mk fun k => ((1 + k).choose 1 : ℚ) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [show (X - 1 : PowerSeries ℚ) ^ 2 = (1 - X) ^ (1 + 1) by ring]
    exact mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) (d := 1)
  · simp

lemma rhs (m : ℕ) :
    coeff (m + 1) ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1)) =
      2 * ((m : ℚ) + 1) - if m = 0 then 1 else 0 := by
  rw [inv_sq, coeff_succ_X_mul, map_sub, coeff_one]
  rw [two_mul, map_add, coeff_mk]
  simp only [Nat.choose_one_right]
  push_cast
  ring

theorem main' : ∀ n : ℕ, 1 ≤ n →
    a (2 * n) = coeff n ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rhs]
  have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [a, hidx]
    norm_num [bernoulli_one]
  · have hb : bernoulli (2 * m + 1) = 0 :=
      bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
    simp only [a, hidx, hb, mul_zero, Rat.den_zero, Nat.cast_one, div_one, if_neg hm.ne']
    push_cast
    ring

end OMA.P326478

theorem OMA.solution : type_of% @OMA.S_oeis_a326478.main := OMA.P326478.main'
