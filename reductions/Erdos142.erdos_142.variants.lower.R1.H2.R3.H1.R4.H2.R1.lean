import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2
-- Credit: @scott-cmd11

/-!
# Balanced-halves, parity-balanced, and length-5 separation for k >= 5 density increment

For every `k ≥ 5` with `A ≥ 3` and `B ≥ 1`, every nonempty `S ⊆ [1, N]` satisfies
`log (4N / |S|) > 1`, so `exp (A * log (4N / |S|)^B) > exp 3 > 16`. This unconditionally proves:
1. All `N < 16` are vacuous.
2. For `N ≥ 16`, both interval halves (`d = 1`, `M = N / 2`) and both parity progressions
   (`d = 2`, `M = N / 2` and `M = (N - 1) / 2`) satisfy `N / exp (A * log (4N / |S|)^B) ≤ M`,
   so any set with a `(1 + c0)` density excess on either half or either parity class closes
   the single-step increment immediately.

The remaining balanced large-scale regime (`16 ≤ N`, half-balanced and parity-balanced) is
split into the base length `k = 5` (`H1`) and longer progressions `k ≥ 6` (`H2`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1

open Erdos142 Real Finset

/-- Single-step quasi-polynomial density increment for balanced 5-AP-free sets (`16 ≤ N`). -/
def H1 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 5 → 0 < S.card →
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

/-- Single-step quasi-polynomial density increment for balanced `k`-AP-free sets (`k ≥ 6`, `16 ≤ N`). -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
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

/-- For any nonempty `S ⊆ [1, N]`, `log (4 * N / |S|) > 1`. -/
lemma one_lt_log_four_div {N : ℕ} {S : Finset ℕ}
    (hSsub : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card) :
    1 < Real.log (4 * (N : ℝ) / (S.card : ℝ)) := by
  have hle : S.card ≤ N := by simpa using card_le_card hSsub
  have hSr : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNr : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSr]
    linarith
  have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le hexp h4)

/-- For `A ≥ 3` and `B ≥ 1`, `exp (A * log (4 * N / |S|)^B) > 16`. -/
lemma sixteen_lt_exp_loss {N : ℕ} {S : Finset ℕ} {A B : ℝ}
    (hSsub : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hA : 3 ≤ A) (hB : 1 ≤ B) :
    (16 : ℝ) < Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := by
  have hlog : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) := (one_lt_log_four_div hSsub hSpos).le
  have hpow : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
    Real.one_le_rpow hlog (by linarith)
  have harg : (3 : ℝ) ≤ A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by nlinarith
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h16 : (16 : ℝ) < Real.exp 3 := by
    rw [he3]
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith
  exact lt_of_lt_of_le h16 (Real.exp_le_exp.mpr harg)

/-- For `16 ≤ N`, any progression of length `M ≥ (N - 1) / 2` satisfies the length bound. -/
lemma length_bound_of_ge_half {N M : ℕ} {S : Finset ℕ} {A B : ℝ}
    (hN : 16 ≤ N) (hM : (N - 1) / 2 ≤ M)
    (hSsub : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hA : 3 ≤ A) (hB : 1 ≤ B) :
    (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) := by
  have hexp := sixteen_lt_exp_loss hSsub hSpos hA hB
  have hMnat : N ≤ 16 * M := by omega
  have hMr : (N : ℝ) ≤ 16 * (M : ℝ) := by exact_mod_cast hMnat
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc (N : ℝ) ≤ 16 * (M : ℝ) := hMr
    _ = (M : ℝ) * 16 := by ring
    _ ≤ (M : ℝ) * Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hexp.le (Nat.cast_nonneg M)

/-- Lift a balanced-only single-step density increment to all `k`-AP-free sets by handling
`N < 16`, interval halves (`d = 1`), and parity classes (`d = 2`) unconditionally. -/
lemma lift_of_balanced {k : ℕ} {A B c0 : ℝ}
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hbal : ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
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
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)) :
    ∃ A' B' c0' : ℝ, 1 ≤ A' ∧ 1 ≤ B' ∧ 0 < c0' ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A' * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B') ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A' * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B') ≤ (M : ℝ) ∧
          (1 + c0') * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ) := by
  refine ⟨A, B, c0, by linarith, hB, hc0, ?_⟩
  intro N S _ hSsub hfree hSpos hexp
  have hN16 : 16 ≤ N := by
    have hlt := lt_of_lt_of_le (sixteen_lt_exp_loss hSsub hSpos hA hB) hexp
    have hnat : (16 : ℕ) < N := by exact_mod_cast hlt
    omega
  by_cases hL : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨0, 1, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA hB, hL⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hR : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨N / 2, 1, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA hB, hR⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hE : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨0, 2, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA hB, hE⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hO : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨1, 2, (N - 1) / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 le_rfl hSsub hSpos hA hB, hO⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact hbal N S hN16 hSsub hfree hSpos hexp
    (lt_of_not_ge hL) (lt_of_not_ge hR) (lt_of_not_ge hE) (lt_of_not_ge hO)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H2 := by
  intro h5 h6 k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · obtain ⟨A, B, c0, hA, hB, hc0, hbal⟩ := h5
    exact lift_of_balanced hA hB hc0 hbal
  · obtain ⟨A, B, c0, hA, hB, hc0, hbal⟩ := h6 k hk6
    exact lift_of_balanced hA hB hc0 hbal

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1
