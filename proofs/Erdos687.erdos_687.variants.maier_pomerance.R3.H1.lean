import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R3.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R3
-- Credit: @muhuuh
-- Pick k with 1/k < ε, e = 2 + 1/k. k-th roots give Y ≤ C x L^e (L = ⌊log₂ x⌋); L ≤ 2 log x,
-- 2^e ≤ 8 and log x ≥ 1 (x ≥ 3) give Y ≤ 8C · x (log x)^(2+ε).

open Filter Asymptotics

namespace OMA.B1Erdos687

theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem natLog_le (x : ℕ) (hx : x ≠ 0) : ((Nat.log 2 x : ℕ) : ℝ) ≤ 2 * Real.log x := by
  have h1 : ((2 : ℝ) ^ (Nat.log 2 x)) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hx
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h4 : (0 : ℝ) ≤ ((Nat.log 2 x : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem pow_eq (L : ℝ) (hL : 0 ≤ L) (j : ℕ) (hj : 1 ≤ j) :
    (L ^ ((2 : ℝ) + 1 / (j : ℝ))) ^ j = L ^ (2 * j + 1) := by
  have hj0 : (j : ℝ) ≠ 0 := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    exact this.ne'
  rw [← Real.rpow_natCast (L ^ ((2 : ℝ) + 1 / (j : ℝ))) j, ← Real.rpow_mul hL,
    ← Real.rpow_natCast L (2 * j + 1)]
  congr 1
  have hinv : (j : ℝ)⁻¹ * (j : ℝ) = 1 := inv_mul_cancel₀ hj0
  push_cast
  linear_combination hinv

theorem two_rpow_three : (2 : ℝ) ^ (3 : ℝ) = 8 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem bridge (Y : ℕ → ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)) :
    ∀ ε > (0 : ℝ), (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 + ε)) := by
  intro ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt hε
  have hjε : (1 : ℝ) / ((j0 + 1 : ℕ) : ℝ) < ε := by push_cast; exact hj0
  have hj1 : (1 : ℝ) / ((j0 + 1 : ℕ) : ℝ) ≤ 1 := by
    have hpos : (1 : ℝ) ≤ ((j0 + 1 : ℕ) : ℝ) := by
      have : 1 ≤ j0 + 1 := by omega
      exact_mod_cast this
    rw [div_le_one (by linarith)]
    exact hpos
  obtain ⟨C, N, hC⟩ := h (j0 + 1) (by omega)
  refine Asymptotics.IsBigO.of_bound (8 * (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max N 3)] with x hx
  have hxN : N ≤ x := le_of_max_le_left hx
  have hx3 : 3 ≤ x := le_of_max_le_right hx
  have hF := hC x hxN
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 x : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLlog : ((Nat.log 2 x : ℕ) : ℝ) ≤ 2 * Real.log x := natLog_le x (by omega)
  have hlog1 : 1 ≤ Real.log x := by
    have h3 : Real.log 3 ≤ Real.log x :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx3)
    linarith [log_three_gt_one]
  have hlog0 : 0 ≤ Real.log x := by linarith
  have he0 : (0 : ℝ) ≤ (2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ) := by positivity
  have hcast : (Y x : ℝ) ^ (j0 + 1) ≤ ((C : ℝ) * (x : ℝ) *
      ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ))) ^ (j0 + 1) := by
    rw [mul_pow, mul_pow, pow_eq _ hL0 (j0 + 1) (by omega)]
    exact_mod_cast hF
  have hYle : (Y x : ℝ) ≤ (C : ℝ) * (x : ℝ) *
      ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hcast
  have h1 : ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) ≤
      (2 * Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow hL0 hLlog he0
  have h2 : (2 * Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) *
        (Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) :=
    Real.mul_rpow (by norm_num) hlog0
  have h3 : (2 : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) ≤ (Real.log x) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hle0 : 0 ≤ (Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg hlog0 _
  have hL8 : ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) ≤
      8 * (Real.log x) ^ (2 + ε) := by
    calc ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) *
            (Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) := h1.trans h2.le
      _ ≤ 8 * (Real.log x) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (h3.trans two_rpow_three.le) hle0
      _ ≤ 8 * (Real.log x) ^ (2 + ε) := by linarith
  rw [Real.norm_natCast, Real.norm_of_nonneg (mul_nonneg hx0 (Real.rpow_nonneg hlog0 _))]
  calc (Y x : ℝ) ≤ (C : ℝ) * (x : ℝ) *
        ((Nat.log 2 x : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / ((j0 + 1 : ℕ) : ℝ)) := hYle
    _ ≤ (C : ℝ) * (x : ℝ) * (8 * (Real.log x) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hL8 (by positivity)
    _ = 8 * (C : ℝ) * ((x : ℝ) * Real.log x ^ (2 + ε)) := by ring

end OMA.B1Erdos687

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3.H1 := by
  intro h
  exact OMA.B1Erdos687.bridge _ h
