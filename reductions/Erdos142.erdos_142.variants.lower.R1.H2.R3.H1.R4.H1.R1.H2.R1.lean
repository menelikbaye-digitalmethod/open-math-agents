import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1
import Mathlib

/-!
# Block density bound, scale cutoff, and heavy 3-AP anchor extraction for 4-AP-free sets

H1 is the elementary block-avoidance density bound 4 * card S <= 3 * (N + 3) for any
4-AP-free subset S of the interval from 1 to N.

H2 restricts the high-triple-count density-increment step to intervals with 24 <= N,
density at most 7 / 8, and an explicit starting point x in S whose 3-AP degree exceeds
(card S)^2 / N. Enlarging A to max A 4 forces N >= Real.exp 4 >= (3 / 2)^8 > 24 since
Real.log (4 * N / card S) >= Real.log 4 > 1; H1 then gives 8 * card S <= 7 * N, and
averaging over x in S extracts the heavy starting point from the total triple count.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3)

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (S : Finset ℕ), 24 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      8 * S.card ≤ 7 * N →
      S.card ^ 3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card →
      (∃ x ∈ S, S.card ^ 2 < N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card) →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        (3 / 2 : ℝ) * ((S.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H2 := by
  intro hblock hcore
  obtain ⟨A, B, hA, hB, hstep⟩ := hcore
  let A' : ℝ := max A 4
  refine ⟨A', B, le_trans hA (le_max_left _ _), hB, ?_⟩
  intro N S hN2 hsub hfree hpos htri F hscale'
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
  have h4_le : (4 : ℝ) ≤ A' * x ^ B := by
    have hA'_ge : (4 : ℝ) ≤ A' := le_max_right _ _
    calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
      _ ≤ A' * 1 := by linarith
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 (by linarith)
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
  have hN24 : 24 ≤ N := by exact_mod_cast h24_le_NR
  have hdens : 8 * S.card ≤ 7 * N := by
    have hb := hblock N S hsub hfree
    omega
  have hanchor : ∃ x ∈ S, S.card ^ 2 < N * ((Finset.Icc 1 N).filter
      (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card := by
    by_contra hall
    push Not at hall
    have hsum_le : N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card ≤ S.card ^ 3 := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ S, N * ((Finset.Icc 1 N).filter
              (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card
          ≤ ∑ _x ∈ S, S.card ^ 2 := Finset.sum_le_sum (fun y hy => hall y hy)
        _ = S.card * S.card ^ 2 := by simp
        _ = S.card ^ 3 := by ring
    omega
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
    hstep N S hN24 hsub hfree hpos hdens htri hanchor hscale
  refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
  exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1
