import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3

open Erdos142 Real

def H1 : Prop :=
  ∀ (A B x : ℝ) (N : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ x →
    Real.exp (max A 4 * x ^ B) ≤ (N : ℝ) → 50 ≤ N

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → 50 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3.H2 := by
  intro h50 hcore k hk5
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore k hk5
  refine ⟨max A 4, B, c0, le_trans hA (le_max_left A 4), hB, hc0, ?_⟩
  intro N S hN2 hsub hfree hpos hdens hscale'
  have hScard_le : S.card ≤ N := by simpa using Finset.card_le_card hsub
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by rw [le_div_iff₀ hSposR]; linarith
  have hx1 : (1 : ℝ) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) := by
    have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) (le_trans hexp1.le hfour)
  have hN50 : 50 ≤ N := h50 A B (Real.log (4 * (N : ℝ) / (S.card : ℝ))) N hA hB hx1 hscale'
  have hxB0 : (0 : ℝ) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := Real.rpow_nonneg (by linarith) B
  have hexp_le : Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      Real.exp (max A 4 * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A 4) hxB0)
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N S hN2 hN50 hsub hfree hpos hdens (hexp_le.trans hscale')
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3
