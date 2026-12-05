import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
import Mathlib

/-!
# Three-term progression dichotomy and heavy anchor extraction for sparse balanced 4-AP-free sets

In the sparse balanced regime (card S)^2 < N, enlarging A to max (max A1 A2) 5 and B to
max B1 B2 forces 48 <= N because Real.log (4 * N / card S) > 1 and Real.exp 5 >= (3 / 2)^10 > 48.
Together with (card S)^2 < N, this gives 6 * card S <= N.

We split the sparse balanced 4-AP-free density-increment step along the total count of
nonconstant three-term arithmetic progressions:
- H1 handles the low-triple-count regime N * sum_{x in S} deg3(x) <= (card S)^3.
- H2 handles the high-triple-count regime (card S)^3 < N * sum_{x in S} deg3(x) and extracts
  by averaging an explicit anchor x in S with (card S)^2 < N * deg3(x).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R1

def H1 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 48 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → S.card ^ 2 < N →
      6 * S.card ≤ N →
      N * ∑ x ∈ S, ((Finset.Icc 1 N).filter (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card ≤
        S.card ^ 3 →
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

def H2 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 48 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → S.card ^ 2 < N →
      6 * S.card ≤ N →
      S.card ^ 3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card →
      (∃ x ∈ S, S.card ^ 2 < N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card) →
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  rintro ⟨A₁, B₁, c₁, hA₁, hB₁, hc₁, hstep₁⟩ ⟨A₂, B₂, c₂, hA₂, hB₂, hc₂, hstep₂⟩
  let A' : ℝ := max (max A₁ A₂) 5
  let B' : ℝ := max B₁ B₂
  let c' : ℝ := min c₁ c₂
  have hA₁_le : A₁ ≤ A' := le_trans (le_max_left A₁ A₂) (le_max_left _ _)
  have hA₂_le : A₂ ≤ A' := le_trans (le_max_right A₁ A₂) (le_max_left _ _)
  have h5_le_A' : (5 : ℝ) ≤ A' := le_max_right _ _
  have hB₁_le : B₁ ≤ B' := le_max_left B₁ B₂
  have hB₂_le : B₂ ≤ B' := le_max_right B₁ B₂
  have hc'_le₁ : c' ≤ c₁ := min_le_left c₁ c₂
  have hc'_le₂ : c' ≤ c₂ := min_le_right c₁ c₂
  refine ⟨A', B', c', le_trans hA₁ hA₁_le, le_trans hB₁ hB₁_le, lt_min hc₁ hc₂, ?_⟩
  intro N S hN16 hsub hfree hpos hsq hscale' hb1 hb2 hb3 hb4
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hx1 : (1 : ℝ) ≤ x :=
    le_of_lt (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.one_lt_log_four_div hsub hpos)
  have hxB'1 : (1 : ℝ) ≤ x ^ B' := Real.one_le_rpow hx1 (by linarith)
  have h5_le : (5 : ℝ) ≤ A' * x ^ B' := by
    calc (5 : ℝ) = 5 * 1 := (mul_one 5).symm
      _ ≤ A' * 1 := by linarith
      _ ≤ A' * x ^ B' := mul_le_mul_of_nonneg_left hxB'1 (by linarith)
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
      _ ≤ Real.exp (A' * x ^ B') := Real.exp_le_exp.mpr h5_le
      _ ≤ (N : ℝ) := hscale'
  have hN48 : 48 ≤ N := by exact_mod_cast h48_le_NR
  have h6S : 6 * S.card ≤ N := by
    by_cases hle6 : S.card ≤ 6
    · omega
    · have hge7 : 7 ≤ S.card := by omega
      nlinarith
  have hlift : ∀ {u v : ℝ} (k : ℕ), u ≤ v →
      (1 + u) * ((S.card : ℝ) / (N : ℝ)) * (k : ℝ) ≤
        (1 + v) * ((S.card : ℝ) / (N : ℝ)) * (k : ℝ) := by
    intro u v k huv
    have hnn1 : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) := by positivity
    have hnn2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hnn1) hnn2
  by_cases hlow : N * ∑ y ∈ S, ((Finset.Icc 1 N).filter (fun d => y + d ∈ S ∧ y + 2 * d ∈ S)).card ≤ S.card ^ 3
  · have hpow1 : x ^ B₁ ≤ x ^ B' := Real.rpow_le_rpow_of_exponent_le hx1 hB₁_le
    have hexp1 : Real.exp (A₁ * x ^ B₁) ≤ Real.exp (A' * x ^ B') :=
      Real.exp_le_exp.mpr (mul_le_mul hA₁_le hpow1 (Real.rpow_nonneg (by linarith) B₁) (by linarith))
    obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
      hstep₁ N S hN48 hsub hfree hpos hsq h6S hlow (le_trans hexp1 hscale')
        (lt_of_lt_of_le hb1 (hlift (N / 2) hc'_le₁))
        (lt_of_lt_of_le hb2 (hlift (N / 2) hc'_le₁))
        (lt_of_lt_of_le hb3 (hlift (N / 2) hc'_le₁))
        (lt_of_lt_of_le hb4 (hlift ((N - 1) / 2) hc'_le₁))
    refine ⟨a, d, M, hd, hM1, hIcc,
      le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp1) hM_lb,
      le_trans (hlift M hc'_le₁) hinc⟩
  · have htri : S.card ^ 3 < N * ∑ y ∈ S, ((Finset.Icc 1 N).filter (fun d => y + d ∈ S ∧ y + 2 * d ∈ S)).card := by
      omega
    have hanchor : ∃ y ∈ S, S.card ^ 2 < N * ((Finset.Icc 1 N).filter
        (fun d => y + d ∈ S ∧ y + 2 * d ∈ S)).card := by
      by_contra hall
      push Not at hall
      have hsum_le : N * ∑ y ∈ S, ((Finset.Icc 1 N).filter
          (fun d => y + d ∈ S ∧ y + 2 * d ∈ S)).card ≤ S.card ^ 3 := by
        rw [Finset.mul_sum]
        calc ∑ y ∈ S, N * ((Finset.Icc 1 N).filter
                (fun d => y + d ∈ S ∧ y + 2 * d ∈ S)).card
            ≤ ∑ _y ∈ S, S.card ^ 2 := Finset.sum_le_sum (fun y hy => hall y hy)
          _ = S.card * S.card ^ 2 := by simp
          _ = S.card ^ 3 := by ring
      omega
    have hpow2 : x ^ B₂ ≤ x ^ B' := Real.rpow_le_rpow_of_exponent_le hx1 hB₂_le
    have hexp2 : Real.exp (A₂ * x ^ B₂) ≤ Real.exp (A' * x ^ B') :=
      Real.exp_le_exp.mpr (mul_le_mul hA₂_le hpow2 (Real.rpow_nonneg (by linarith) B₂) (by linarith))
    obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
      hstep₂ N S hN48 hsub hfree hpos hsq h6S htri hanchor (le_trans hexp2 hscale')
        (lt_of_lt_of_le hb1 (hlift (N / 2) hc'_le₂))
        (lt_of_lt_of_le hb2 (hlift (N / 2) hc'_le₂))
        (lt_of_lt_of_le hb3 (hlift (N / 2) hc'_le₂))
        (lt_of_lt_of_le hb4 (hlift ((N - 1) / 2) hc'_le₂))
    refine ⟨a, d, M, hd, hM1, hIcc,
      le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp2) hM_lb,
      le_trans (hlift M hc'_le₂) hinc⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R1
