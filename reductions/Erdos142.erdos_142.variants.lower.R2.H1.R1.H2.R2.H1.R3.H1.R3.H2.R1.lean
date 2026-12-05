import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3
import Mathlib

/-!
Reduce the grid-deficit step to the missing cubic extremal estimate.

`H1` is the global cubic upper bound for four-AP-free sets.  `H2` is the strict
exponent comparison which prevents a proposed competitor from exceeding that
cubic bound.  Taking the two-by-two grid and exponent `2 / 3` makes the
deficit threshold in the parent step contradict `H1`, so the required cell
extraction is vacuous.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1

open Erdos142 Finset Real

/-- Cubic upper bound for a four-AP-free subset in terms of the three-AP
extremal number. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    A.card ^ 3 ≤ K * N * (r 3 N) ^ 2

/-- A four-AP-free set already below a cubic bound cannot strictly exceed the
corresponding `2 / 3` power threshold. -/
def H2 : Prop :=
  ∀ (K N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    A.card ^ 3 ≤ K * N * (r 3 N) ^ 2 →
    (((K : ℝ) + 1) * (N : ℝ) *
      ((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 ≤ (A.card : ℝ) ^ 3 →
    False

theorem main :
    H1 → H2 →
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H2 := by
  rintro ⟨K, hK⟩ hthreshold
  refine ⟨2, 2, 2 / 3, (K : ℝ) + 1, by norm_num, by norm_num, by norm_num,
    by positivity, ?_⟩
  intro M A hM hA hfree hcross
  let N : ℕ := 2 * 2 * M
  have hN : 0 < N := by
    dsimp [N]
    omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : 0 ≤ (r 3 N : ℝ) / (N : ℝ) := by positivity
  have hcube := hK N A hN hA hfree
  have hcubeR : (A.card : ℝ) ^ 3 ≤ (K : ℝ) * (N : ℝ) * (r 3 N : ℝ) ^ 2 := by
    exact_mod_cast hcube
  have hpower :
      (((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
        ((r 3 N : ℝ) / (N : ℝ)) ^ 2 := by
    calc
      (((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
          (((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      _ = ((r 3 N : ℝ) / (N : ℝ)) ^ ((2 / 3 : ℝ) * 3) :=
        (Real.rpow_mul hx _ _).symm
      _ = ((r 3 N : ℝ) / (N : ℝ)) ^ 2 := by norm_num
  have hupper :
      (A.card : ℝ) ^ 3 ≤
        (((K : ℝ) + 1) * (N : ℝ) *
          ((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := by
    calc
      (A.card : ℝ) ^ 3 ≤ (K : ℝ) * (N : ℝ) * (r 3 N : ℝ) ^ 2 := hcubeR
      _ ≤ ((K : ℝ) + 1) ^ 3 * (N : ℝ) * (r 3 N : ℝ) ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (K : ℝ),
          pow_nonneg (Nat.cast_nonneg (α := ℝ) K) 3]
      _ = (((K : ℝ) + 1) * (N : ℝ) *
          ((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 := by
        rw [mul_pow, mul_pow, hpower]
        field_simp
  have hcrossR :
      (((K : ℝ) + 1) * (N : ℝ) *
        ((r 3 N : ℝ) / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 < (A.card : ℝ) ^ 3 := by
    have := hcross
    dsimp [N] at this ⊢
    gcongr
  exfalso
  exact hthreshold K N A hN hA hfree hcube (le_of_lt hcrossR)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
