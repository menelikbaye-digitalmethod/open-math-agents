import OMAStatements.S_mo_273733
import Mathlib

-- Problem mo-273733: the guess |S| ≤ m - 1 is false. For N = 935 = 5 · 11 · 17 (m = 3) and
-- a = 155, the fractional parts are {155/5} = 0, {155/11} = 1/11, {155/17} = 2/17,
-- {155/55} = 9/11, {155/85} = 14/17, {155/187} = 155/187, {155/935} = 31/187, so
-- S = -8/11 - 12/17 - 124/187 = -392/187 and |S| > 2.

open OMA.S_mo_273733

namespace OMA.P_mo_273733

theorem pf : Nat.primeFactors 935 = {5, 11, 17} := by
  have h : (935 : ℕ) = 5 * 11 * 17 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  decide

theorem qsum :
    (∑ T ∈ (({5, 11, 17} : Finset ℕ).powerset.filter (fun T => T.Nonempty)),
      (-1 : ℚ) ^ (T.card + 1) * (((155 % ∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)))
      = -392 / 187 := by
  decide +kernel

theorem S_val : S 935 155 = -392 / 187 := by
  unfold S
  rw [pf]
  have : ∀ T ∈ (({5, 11, 17} : Finset ℕ).powerset.filter (fun T => T.Nonempty)),
      (-1 : ℝ) ^ (T.card + 1) * Int.fract (((155 : ℕ) : ℝ) / ∏ p ∈ T, (p : ℝ)) =
      (((-1 : ℚ) ^ (T.card + 1) * (((155 % ∏ p ∈ T, p : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)) : ℚ) : ℝ) := by
    intro T _
    rw [← Nat.cast_prod, Int.fract_div_natCast_eq_div_natCast_mod]
    push_cast
    ring
  rw [Finset.sum_congr rfl this, ← Rat.cast_sum, qsum]
  push_cast
  ring

theorem main_disproof : ¬ (type_of% @OMA.S_mo_273733.main) := by
  intro h
  have h1 := h 935 155 (by norm_num) (by norm_num)
  rw [S_val, pf] at h1
  norm_num [abs_of_neg] at h1

end OMA.P_mo_273733

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273733.main) := OMA.P_mo_273733.main_disproof
