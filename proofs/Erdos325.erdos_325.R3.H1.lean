import OMAReductions.R_Erdos325_erdos_325_R3
import Mathlib

open Asymptotics Filter

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R3.H1 := by
  intro hcore k hk
  obtain ⟨C, N₀, hC, hb⟩ := hcore k hk
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hk0 : k ≠ 0 := by omega
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun x hx => ?_⟩
  set c := Erdos325.cardIsSumThreePowerBelow k x
  have hR : (x : ℝ) ^ (3 : ℕ) ≤ (C : ℝ) * (c : ℝ) ^ k := by exact_mod_cast hb x hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hb0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1 : ((x : ℝ) ^ (3 : ℕ)) ^ (((k : ℕ) : ℝ)⁻¹) ≤ ((C : ℝ) * (c : ℝ) ^ k) ^ (((k : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hx0 _) hR hb0
  rw [Real.mul_rpow hC0 (pow_nonneg hc0 _), Real.pow_rpow_inv_natCast hc0 hk0] at h1
  have h2 : (C : ℝ) ^ (((k : ℕ) : ℝ)⁻¹) ≤ C := by
    calc (C : ℝ) ^ (((k : ℕ) : ℝ)⁻¹) ≤ (C : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hC1
          have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          exact inv_le_one_of_one_le₀ this
      _ = C := Real.rpow_one _
  have e : (3 / k : ℝ) = ((3 : ℕ) : ℝ) * ((k : ℕ) : ℝ)⁻¹ := by
    push_cast
    ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.norm_of_nonneg hc0, e,
    Real.rpow_mul hx0, Real.rpow_natCast]
  calc ((x : ℝ) ^ (3 : ℕ)) ^ (((k : ℕ) : ℝ)⁻¹)
      ≤ (C : ℝ) ^ (((k : ℕ) : ℝ)⁻¹) * c := h1
    _ ≤ C * c := mul_le_mul_of_nonneg_right h2 hc0
