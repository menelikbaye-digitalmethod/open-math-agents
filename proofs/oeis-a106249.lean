import OMAStatements.S_oeis_a106249
import Mathlib

-- Problem: oeis-a106249
-- Shorter proof: @Rolandjg
-- Multiply the four-periodic summand series by the geometric series; its coefficients
-- are the desired partial sums.

namespace OMA.Sol_a106249
open PowerSeries OMA.S_oeis_a106249

def f (k : ℕ) : ℤ := if k % 4 = 1 then -1 else 1

theorem jac (k : ℕ) : jacobiSym ((2 : ℤ) ^ k) (2 * k + 1) = f k := by
  rw [jacobiSym.pow_left, jacobiSym.at_two (by exact odd_two_mul_add_one k), ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [if_neg (by omega)]
  unfold f
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, this, by omega⟩
  interval_cases r
  · rw [if_pos (by omega), if_neg (by omega)]; simp
  · rw [if_neg (by omega), if_pos (by omega)]
    exact Odd.neg_one_pow ⟨2 * q, by omega⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    exact Even.neg_one_pow ⟨2 * q + 1, by omega⟩
  · rw [if_pos (by omega), if_neg (by omega)]; simp

theorem l2 : mk f * (1 - X ^ 4) = num := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, num]
  rcases n with _ | _ | _ | _ | m
  · simp [f]
  · simp [f, coeff_X, coeff_X_pow]
  · simp [f, coeff_X, coeff_X_pow]
  · simp [f, coeff_X, coeff_X_pow]
  · rw [if_pos (by omega), coeff_mk]
    have e : m + 1 + 1 + 1 + 1 - 4 = m := by omega
    rw [e]
    simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow]
    have : f (m + 1 + 1 + 1 + 1) = f m := by unfold f; congr 1; simp only [eq_iff_iff]; omega
    rw [this]
    simp
end OMA.Sol_a106249

open OMA.Sol_a106249 PowerSeries OMA.S_oeis_a106249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a106249.main := by
  intro n
  have hn : (mk f * mk 1 : PowerSeries ℤ) * den = num := by
    calc
      _ = (mk 1 * (1 - X)) * (mk f * (1 - X ^ 4)) := by unfold den; ring
      _ = num := by rw [mk_one_mul_one_sub_eq_one, l2, one_mul]
  have hgf : gf = mk f * mk 1 := by
    have h := congrArg (fun F => F * invOfUnit den 1) hn
    simpa only [mul_assoc, mul_invOfUnit den 1 (by simp [den]), mul_one, gf] using h.symm
  rw [a, hgf, coeff_mul]
  simp only [coeff_mk, Pi.one_apply, mul_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => f i)]
  exact Finset.sum_congr rfl (fun k _ => (jac k).symm)
