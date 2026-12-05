import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2
-- Credit: @drdedge

/-! Large-scale (`150 ≤ N`), spatial trisection (`N / 3`), and two-sided mod-3 fiber
equidistribution reduction for `4`-AP-free single-step density increment. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4

open Erdos142 Real

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (c0 : ℝ), 150 ≤ N → S ⊆ Finset.Icc 1 N → 0 < c0 →
    (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
    (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
    (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) ∧
    (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
      (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ))

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ c0 ≤ 1 / 12 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 150 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
      (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
        (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) →
      (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
      (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
        (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3.H2 := by
  intro h1 h2
  rcases h2 with ⟨A, B, c0, hA, hB, hc0pos, hc0le, hstep⟩
  let L : ℝ := Real.log 150
  let A' : ℝ := max A L
  refine ⟨A', B, c0, le_trans hA (le_max_left A L), hB, hc0pos, ?_⟩
  intro N S hN16 hsub hfree hpos hdens hscale'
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
    have h1_le : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1_le
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have hA'_pos : (0 : ℝ) ≤ A' := by
    have : (1 : ℝ) ≤ A' := le_trans hA (le_max_left A L)
    linarith
  have hL_le : L ≤ A' * x ^ B := by
    calc L ≤ A' := le_max_right A L
      _ = A' * 1 := (mul_one A').symm
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 hA'_pos
  have h150_le_exp' : (150 : ℝ) ≤ Real.exp (A' * x ^ B) := by
    calc (150 : ℝ) = Real.exp L := (Real.exp_log (by norm_num : (0 : ℝ) < 150)).symm
      _ ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr hL_le
  have h150_le_NR : (150 : ℝ) ≤ (N : ℝ) := le_trans h150_le_exp' hscale'
  have hN150 : 150 ≤ N := by exact_mod_cast h150_le_NR
  have hMdiv150 : ∀ M : ℕ, N / 4 ≤ M → (N : ℝ) / Real.exp (A' * x ^ B) ≤ (M : ℝ) := by
    intro M hM
    have h4M : (N : ℝ) / 150 ≤ (M : ℝ) := by
      have hM_int : N ≤ 150 * M := by omega
      have hM_R : (N : ℝ) ≤ 150 * (M : ℝ) := by exact_mod_cast hM_int
      linarith
    have hdiv : (N : ℝ) / Real.exp (A' * x ^ B) ≤ (N : ℝ) / 150 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) h150_le_exp'
    exact le_trans hdiv h4M
  by_cases hthird :
      ∃ t < 3, (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)
  · rcases hthird with ⟨t, ht3, hinc⟩
    refine ⟨t * (N / 3), 1, N / 3, one_pos, by omega, ?_, hMdiv150 (N / 3) (by omega), ?_⟩
    · intro j hj
      have hjI := Finset.mem_Icc.mp hj
      have hmul : t * (N / 3) ≤ 2 * (N / 3) := Nat.mul_le_mul_right _ (by omega)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simpa [one_mul] using hinc
  · push Not at hthird
    by_cases hmod :
        ∃ r < 3, (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)
    · rcases hmod with ⟨r, hr3, hinc⟩
      refine ⟨r, 3, (N - r) / 3, by norm_num, by omega, ?_, hMdiv150 ((N - r) / 3) (by omega), hinc⟩
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · push Not at hmod
      have heq := h1 N S c0 hN150 hsub hc0pos hthird hmod
      have hxB_nonneg : 0 ≤ x ^ B := Real.rpow_nonneg (by linarith) B
      have hAx_le : A * x ^ B ≤ A' * x ^ B :=
        mul_le_mul_of_nonneg_right (le_max_left A L) hxB_nonneg
      have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
        Real.exp_le_exp.mpr hAx_le
      have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
      obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
        hstep N S hN150 hsub hfree hpos hdens hscale hthird heq.1 hmod heq.2
      refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4
