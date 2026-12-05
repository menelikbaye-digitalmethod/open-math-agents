import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
import Mathlib

/-!
# Block density bound, scale cutoff, and cardinality lower bound for dense balanced 4-AP-free sets

H1 is the elementary block-avoidance density bound 4 * card S <= 3 * (N + 3) for any
4-AP-free subset S of the interval from 1 to N.

H2 restricts the dense balanced 4-AP-free density-increment step to intervals with 48 <= N,
density at most 7 / 8, and cardinality at least 7. Enlarging A to max A 5 forces
N >= Real.exp 5 >= (3 / 2) ^ 10 > 48 because Real.log (4 * N / card S) >= Real.log 4 > 1.
Combining 48 <= N with H1 gives 8 * card S <= 7 * N, and 48 <= N <= (card S) ^ 2 forces 7 <= card S.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3)

def H2 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 48 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 7 ≤ S.card → N ≤ S.card ^ 2 →
      8 * S.card ≤ 7 * N →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H1 := by
  intro hblock hcore
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore
  let A' : ℝ := max A 5
  refine ⟨A', B, c0, le_trans hA (le_max_left _ _), hB, hc0, ?_⟩
  intro N S hN16 hsub hfree hpos hsq hscale' hb1 hb2 hb3 hb4
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hScard_le : S.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSposR]
    linarith
  have hexp1_lt4 : Real.exp 1 < 4 := by
    linarith [Real.exp_one_lt_d9]
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have h5_le : (5 : ℝ) ≤ A' * x ^ B := by
    have hA'_ge : (5 : ℝ) ≤ A' := le_max_right _ _
    calc (5 : ℝ) = 5 * 1 := (mul_one 5).symm
      _ ≤ A' * 1 := by linarith
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 (by linarith)
  have h48_le_exp5 : (48 : ℝ) ≤ Real.exp 5 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow10 : (3 / 2 : ℝ) ^ 10 ≤ (Real.exp (1 / 2 : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h32 10
    have hexp10 : (Real.exp (1 / 2 : ℝ)) ^ 10 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp10] at hpow10
    linarith [show (48 : ℝ) ≤ (3 / 2 : ℝ) ^ 10 by norm_num]
  have h48_le_NR : (48 : ℝ) ≤ (N : ℝ) := by
    calc (48 : ℝ) ≤ Real.exp 5 := h48_le_exp5
      _ ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr h5_le
      _ ≤ (N : ℝ) := hscale'
  have hN48 : 48 ≤ N := by exact_mod_cast h48_le_NR
  have hS7 : 7 ≤ S.card := by
    by_contra hlt
    have hle6 : S.card ≤ 6 := by omega
    nlinarith
  have hdens : 8 * S.card ≤ 7 * N := by
    have hb := hblock N S hsub hfree
    omega
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N S hN48 hsub hfree hS7 hsq hdens hscale hb1 hb2 hb3 hb4
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1
