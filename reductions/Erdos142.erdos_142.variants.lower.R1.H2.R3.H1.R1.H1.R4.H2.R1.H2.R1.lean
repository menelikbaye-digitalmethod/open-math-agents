import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Bertrand Prime-Cyclic `ZMod p` Transfer for `k`-AP-Free Interval Density (`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H2` (stretched-exponential `k`-AP-free density bound on `[1, L]`) to prime
cyclic groups `ZMod p` (`H2`) via the no-wraparound Bertrand prime embedding `p ∈ (2 * k * L, 4 * k * L]` (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1_H2_R1

open Finset Real
open scoped Classical

/-- No-wraparound Bertrand prime embedding: every `k`-AP-free `S ⊆ Icc 1 L` (`2 ≤ k`, `1 ≤ L`)
embeds injectively into a `k`-AP-free `E ⊆ ZMod p` for a prime `p ∈ (2 * k * L, 4 * k * L]`. -/
def H1 : Prop :=
  ∀ k L : ℕ, 2 ≤ k → 1 ≤ L →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
      (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) →
      ∃ p : ℕ, p.Prime ∧ 2 * k * L < p ∧ p ≤ 4 * k * L ∧
        ∃ E : Finset (ZMod p), E.card = S.card ∧
          ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E

/-- Core: stretched-exponential density bound (`0 < ε₀ < 1`) for `k`-AP-free subsets `E ⊆ ZMod p`
of sufficiently large prime cyclic groups (`4 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₁ c₀ ε₀ : ℝ, 0 < C₁ ∧ 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H2 := by
  intro hembed hcore k hk
  obtain ⟨C₁, c₀, ε₀, hC₁, hc₀, hε₀, hε₁, P₀, hP₀⟩ := hcore k hk
  refine ⟨4 * (k : ℝ) * C₁, c₀, ε₀, by positivity, hc₀, hε₀, hε₁, max P₀ 2, ?_⟩
  intro L hL S hSI hfree
  have hL1 : 1 ≤ L := by omega
  obtain ⟨p, hp, hlt, hle, E, hEcard, hEfree⟩ := hembed k L (by omega) hL1 S hSI hfree
  have hP₀p : P₀ ≤ p := by
    have hLge : P₀ ≤ L := (le_max_left P₀ 2).trans hL
    have h1 : L ≤ 2 * k * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hbound := hP₀ p hp hP₀p E hEfree
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLp_nat : L ≤ p := by
    have h1 : L ≤ 2 * k * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hLp_r : (L : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hLp_nat
  have hlog_le : Real.log (L : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hL_pos hLp_r
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL1)
  have hrpow_le : (Real.log (L : ℝ)) ^ ε₀ ≤ (Real.log (p : ℝ)) ^ ε₀ :=
    Real.rpow_le_rpow hlogL_nn hlog_le hε₀.le
  have hexp_le : Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) ≤
      Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hp_le : (p : ℝ) ≤ 4 * (k : ℝ) * (L : ℝ) := by exact_mod_cast hle
  have hE_eq : (S.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEcard.symm
  rw [hE_eq]
  calc (E.card : ℝ)
      ≤ C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := hbound
    _ ≤ C₁ * (4 * (k : ℝ) * (L : ℝ)) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_le hC₁.le) hexp_le (Real.exp_pos _).le (by positivity)
    _ = 4 * (k : ℝ) * C₁ * (L : ℝ) * Real.exp (-c₀ * (Real.log (L : ℝ)) ^ ε₀) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1_H2_R1
