import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2
-- Credit: @tsik2011-dev

/-!
# Asymptotic Dyadic Threshold Absorption and k = 4 vs k >= 5 Regime Split

Splits the dyadic stretched-exponential bound `r k (2 ^ m) <= C * 2 ^ m * exp(-c * m ^ ε)`
(`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3.H2`) into the quadratic Fourier
regime `k = 4` (`H1`) and the higher-order Gowers uniformity regime `k >= 5` (`H2`), while
unconditionally relaxing `∀ m >= 1` to an arbitrary asymptotic dyadic threshold `∃ M, ∀ m >= M`
by absorbing the finite prefix `1 <= m < M` into the leading constant `C`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2

open scoped BigOperators
open Erdos142 Real

private theorem dyadic_threshold_upgrade {k : ℕ}
    (hasymp : ∃ M : ℕ, ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ m : ℕ, M ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ m : ℕ, 1 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
  obtain ⟨M, C, c, ε, hC, hc, hε, hM⟩ := hasymp
  let S : ℝ := ∑ j ∈ Finset.Ico 1 M, (r k (2 ^ j) : ℝ)
  let C₀ : ℝ := S * Real.exp (c * (M : ℝ) ^ ε)
  let C' : ℝ := max C C₀
  refine ⟨C', c, ε, lt_of_lt_of_le hC (le_max_left C C₀), hc, hε, fun m hm1 => ?_⟩
  by_cases hmM : M ≤ m
  · exact (hM m hmM).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C C₀) (by positivity)) (Real.exp_nonneg _))
  · have hm_mem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm1, Nat.lt_of_not_ge hmM⟩
    have hr_le_S : (r k (2 ^ m) : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun j => (r k (2 ^ j) : ℝ)) (fun j _ => Nat.cast_nonneg _) hm_mem
    have hS_nonneg : 0 ≤ S := (Nat.cast_nonneg _).trans hr_le_S
    have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hmM))
    have hrpow : (m : ℝ) ^ ε ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_M hε.le
    have hexp_le : Real.exp (c * (m : ℝ) ^ ε) ≤ Real.exp (c * (M : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow hc.le)
    have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hprod_le : (r k (2 ^ m) : ℝ) * Real.exp (c * (m : ℝ) ^ ε) ≤ C₀ * (2 : ℝ) ^ m := by
      calc
        (r k (2 ^ m) : ℝ) * Real.exp (c * (m : ℝ) ^ ε)
          ≤ S * Real.exp (c * (M : ℝ) ^ ε) :=
            mul_le_mul hr_le_S hexp_le (Real.exp_nonneg _) hS_nonneg
        _ = C₀ * 1 := (mul_one C₀).symm
        _ ≤ C₀ * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h1_le_2m (by dsimp [C₀]; positivity)
    calc
      (r k (2 ^ m) : ℝ)
        = ((r k (2 ^ m) : ℝ) * Real.exp (c * (m : ℝ) ^ ε)) * Real.exp (-c * (m : ℝ) ^ ε) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (C₀ * (2 : ℝ) ^ m) * Real.exp (-c * (m : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)
      _ ≤ (C' * (2 : ℝ) ^ m) * Real.exp (-c * (m : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C C₀) (by positivity)) (Real.exp_nonneg _)
      _ = C' * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring

/-- Asymptotic dyadic stretched-exponential upper bound for 4-term progressions (`k = 4`). -/
def H1 : Prop :=
  ∃ M : ℕ, ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, M ≤ m → (r 4 (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

/-- Asymptotic dyadic stretched-exponential upper bound for `k`-term progressions (`k >= 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ M : ℕ, ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, M ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3.H2 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact dyadic_threshold_upgrade h4
  · exact dyadic_threshold_upgrade (h5 k (by omega))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2
