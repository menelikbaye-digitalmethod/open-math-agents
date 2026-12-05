import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1
import Mathlib

/-!
# Block density bound and large-scale restriction for low-triple-degree 4-AP-free sets

H1 is the elementary block-avoidance density bound 4 * card T <= 3 * (N + 3) for any
4-AP-free subset T of the interval from 1 to N.

H2 restricts the low-triple-degree density-increment step to intervals with 24 <= N and
subsets with density at most 7 / 8. Replacing A by max A (4 * 2 ^ B) forces
A' * (Real.log (2 * N / card T)) ^ B >= 4 because Real.log (2 * N / card T) >= Real.log 2 >= 1 / 2,
which gives N >= Real.exp 4 >= (3 / 2) ^ 8 > 24. Combining 24 <= N with H1 yields 8 * card T <= 7 * N.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (N : ℕ) (T : Finset ℕ), T ⊆ Finset.Icc 1 N →
    (T : Set ℕ).IsAPOfLengthFree 4 → 4 * T.card ≤ 3 * (N + 3)

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 24 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      8 * T.card ≤ 7 * N →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2 * d ∈ T)).card ≤ 16 * T.card ^ 2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        2 * ((T.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ T)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H1 := by
  intro hblock hcore
  obtain ⟨A, B, hA, hB, hstep⟩ := hcore
  let A' : ℝ := max A (4 * (2 : ℝ) ^ B)
  refine ⟨A', B, le_trans hA (le_max_left _ _), hB, ?_⟩
  intro N T hN2 hsub hfree hpos hdeg F hscale'
  let x : ℝ := Real.log (2 * (N : ℝ) / (T.card : ℝ))
  have hTcard_le : T.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hTposR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hpos
  have hTleNR : (T.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hTcard_le
  have htwo_le : (2 : ℝ) ≤ 2 * (N : ℝ) / (T.card : ℝ) := by
    rw [le_div_iff₀ hTposR]
    linarith
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 4 := by
      rw [← Real.exp_add]
      have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hx_half : (1 / 2 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp (1 / 2 : ℝ)) ≤ Real.log (2 * (N : ℝ) / (T.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos _) (le_trans hexp_half_le htwo_le)
    simpa [x] using h1
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hhalf_pow : ((1 / 2 : ℝ)) ^ B ≤ x ^ B :=
    Real.rpow_le_rpow (by norm_num) hx_half hB0
  have hpow_prod : (2 : ℝ) ^ B * ((1 / 2 : ℝ)) ^ B = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h4_le : (4 : ℝ) ≤ A' * x ^ B := by
    have hA'_ge : 4 * (2 : ℝ) ^ B ≤ A' := le_max_right _ _
    have hA'_nn : (0 : ℝ) ≤ A' := by
      have : (1 : ℝ) ≤ A' := le_trans hA (le_max_left _ _)
      linarith
    have hxB_nn : (0 : ℝ) ≤ x ^ B := Real.rpow_nonneg (by linarith) B
    calc (4 : ℝ) = (4 * (2 : ℝ) ^ B) * ((1 / 2 : ℝ)) ^ B := by
          rw [mul_assoc, hpow_prod, mul_one]
      _ ≤ A' * ((1 / 2 : ℝ)) ^ B :=
          mul_le_mul_of_nonneg_right hA'_ge (Real.rpow_nonneg (by norm_num) B)
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hhalf_pow hA'_nn
  have h24_le_exp4 : (24 : ℝ) ≤ Real.exp 4 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow8 : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) h32 8
    have hexp8 : (Real.exp (1 / 2 : ℝ)) ^ 8 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp8] at hpow8
    linarith [show (24 : ℝ) ≤ (3 / 2 : ℝ) ^ 8 by norm_num]
  have h24_le_NR : (24 : ℝ) ≤ (N : ℝ) := by
    calc (24 : ℝ) ≤ Real.exp 4 := h24_le_exp4
      _ ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr h4_le
      _ ≤ (N : ℝ) := hscale'
  have hN24 : 24 ≤ N := by
    exact_mod_cast h24_le_NR
  have hdens : 8 * T.card ≤ 7 * N := by
    have hb := hblock N T hsub hfree
    omega
  have hxB_nn : (0 : ℝ) ≤ x ^ B := Real.rpow_nonneg (by linarith) B
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hxB_nn)
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N T hN24 hsub hfree hpos hdens hdeg hscale
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R1
