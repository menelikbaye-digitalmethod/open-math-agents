import OMAReductions.R_Erdos1087_erdos_1087_R3
import Mathlib

-- Step Erdos1087.erdos_1087.R3.H1: hypothesis H1 of reduction Erdos1087.erdos_1087.R3
-- Credit: @muhuuh
-- Pick k with 1/k < ε. Then (C n^(3+1/k))^k = C^k n^(3k+1) ≥ f(n)^k, so f(n) ≤ C n^(3+1/k) ≤ C n^(3+ε)
-- for n ≥ 1.

open Filter Asymptotics

namespace OMA.B1Erdos1087

theorem pow_eq (L : ℝ) (hL : 0 ≤ L) (j : ℕ) (hj : 1 ≤ j) :
    (L ^ ((3 : ℝ) + 1 / (j : ℝ))) ^ j = L ^ (3 * j + 1) := by
  have hj0 : (j : ℝ) ≠ 0 := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    exact this.ne'
  rw [← Real.rpow_natCast (L ^ ((3 : ℝ) + 1 / (j : ℝ))) j, ← Real.rpow_mul hL,
    ← Real.rpow_natCast L (3 * j + 1)]
  congr 1
  have hinv : (j : ℝ)⁻¹ * (j : ℝ) = 1 := inv_mul_cancel₀ hj0
  push_cast
  linear_combination hinv

theorem bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n ^ k ≤ C ^ k * n ^ (3 * k + 1)) :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) := by
  intro ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt hε
  have hjε : (1 : ℝ) / ((j0 + 1 : ℕ) : ℝ) < ε := by push_cast; exact hj0
  obtain ⟨C, N₀, hC⟩ := h (j0 + 1) (by omega)
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  set j := j0 + 1 with hj
  have hF := hC n hnN
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hcast : (f n : ℝ) ^ j ≤ ((C : ℝ) * (n : ℝ) ^ ((3 : ℝ) + 1 / (j : ℝ))) ^ j := by
    rw [mul_pow, pow_eq (n : ℝ) hn0 j (by omega)]
    exact_mod_cast hF
  have hfle : (f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) + 1 / (j : ℝ)) :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hcast
  have hpow : (n : ℝ) ^ ((3 : ℝ) + 1 / (j : ℝ)) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  calc (f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) + 1 / (j : ℝ)) := hfle
    _ ≤ (C : ℝ) * (n : ℝ) ^ (3 + ε) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)

end OMA.B1Erdos1087

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R3.H1 := by
  intro h
  exact OMA.B1Erdos1087.bridge _ h
