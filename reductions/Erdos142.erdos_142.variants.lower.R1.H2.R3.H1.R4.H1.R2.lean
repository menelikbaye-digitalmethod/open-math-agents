import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1
-- Credit: @scott-cmd11

/-!
# Balanced-halves, parity-balanced, and density-regime reduction for 4-AP density increment

For `A ≥ 3` and `B ≥ 1`, every 4-AP-free set `S ⊆ [1, N]` satisfies `log (4N / |S|) > 1`, so
`exp (A * log (4N / |S|)^B) > exp 3 > 16`. This unconditionally proves:
1. All `N < 16` are vacuous.
2. For `N ≥ 16`, both interval halves (`d = 1`, `M = N / 2`) and both parity progressions
   (`d = 2`, `M = N / 2` and `M = (N - 1) / 2`) automatically satisfy the length lower bound
   `N / exp (A * log (4N / |S|)^B) ≤ M`. Thus any set with a `(1 + c0)` density excess on
   either half or either parity class closes the single-step increment immediately.

The remaining balanced regime (half-balanced and parity-balanced, `16 ≤ N`) is split at
`|S| ≥ sqrt N` (`H1`: `N ≤ |S|^2`) versus `|S| < sqrt N` (`H2`: `|S|^2 < N`), merging
independent `(A, B, c0)` parameters via `A = max (max A₁ A₂) 3`, `B = max B₁ B₂`, `c0 = min c₁ c₂`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2

open Erdos142 Real Finset

/-- Dense balanced regime (`N ≤ |S|^2`, `16 ≤ N`, balanced on halves and parity classes). -/
def H1 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → N ≤ S.card ^ 2 →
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

/-- Sparse balanced regime (`|S|^2 < N`, `16 ≤ N`, balanced on halves and parity classes). -/
def H2 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → S.card ^ 2 < N →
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

/-- Monotonicity of `exp (A * log (4 * N / |S|)^B)` in `A` and `B`. -/
lemma exp_loss_mono {N : ℕ} {S : Finset ℕ} {A₁ A B₁ B : ℝ}
    (hSsub : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A) (hB : B₁ ≤ B) :
    Real.exp (A₁ * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B₁) ≤
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := by
  have hlog : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) := (one_lt_log_four_div hSsub hSpos).le
  have hpow : Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B₁ ≤
      Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
    Real.rpow_le_rpow_of_exponent_le hlog hB
  apply Real.exp_le_exp.mpr
  calc A₁ * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B₁
      ≤ A₁ * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
        mul_le_mul_of_nonneg_left hpow hA₁
    _ ≤ A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by linarith) _)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H1 := by
  rintro ⟨A₁, B₁, c₁, hA₁, hB₁, hc₁, h1⟩ ⟨A₂, B₂, c₂, hA₂, hB₂, hc₂, h2⟩
  let A := max A₁ A₂
  let B := max B₁ B₂
  let c0 := min c₁ c₂
  have hA3 : 3 ≤ A := le_trans hA₁ (le_max_left _ _)
  have hB1 : 1 ≤ B := le_trans hB₁ (le_max_left _ _)
  have hc0 : 0 < c0 := lt_min hc₁ hc₂
  refine ⟨A, B, c0, by linarith, hB1, hc0, ?_⟩
  intro N S hN2 hSsub hfree hSpos hexp
  have hN16 : 16 ≤ N := by
    have hlt := lt_of_lt_of_le (sixteen_lt_exp_loss hSsub hSpos hA3 hB1) hexp
    have hnat : (16 : ℕ) < N := by exact_mod_cast hlt
    omega
  by_cases hL : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨0, 1, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA3 hB1, hL⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hR : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨N / 2, 1, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA3 hB1, hR⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hE : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨0, 2, N / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 (by omega) hSsub hSpos hA3 hB1, hE⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hO : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨1, 2, (N - 1) / 2, by decide, by omega, ?_,
      length_bound_of_ge_half hN16 le_rfl hSsub hSpos hA3 hB1, hO⟩
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hL' := lt_of_not_ge hL
  have hR' := lt_of_not_ge hR
  have hE' := lt_of_not_ge hE
  have hO' := lt_of_not_ge hO
  by_cases hdens : N ≤ S.card ^ 2
  · have hmono := exp_loss_mono hSsub hSpos (by linarith) (le_max_left A₁ A₂) (le_max_left B₁ B₂)
    have hc1le : c0 ≤ c₁ := min_le_left _ _
    have hL1 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c₁) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hL' (by gcongr)
    have hR1 : (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c₁) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hR' (by gcongr)
    have hE1 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c₁) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hE' (by gcongr)
    have hO1 : (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c₁) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hO' (by gcongr)
    obtain ⟨a, d, M, hd, hM, hsub, hlen, hinc⟩ :=
      h1 N S hN16 hSsub hfree hSpos hdens (hmono.trans hexp) hL1 hR1 hE1 hO1
    refine ⟨a, d, M, hd, hM, hsub, ?_, ?_⟩
    · exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hmono) hlen
    · exact le_trans (by gcongr) hinc
  · have hmono := exp_loss_mono hSsub hSpos (by linarith) (le_max_right A₁ A₂) (le_max_right B₁ B₂)
    have hc2le : c0 ≤ c₂ := min_le_right _ _
    have hL2 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c₂) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hL' (by gcongr)
    have hR2 : (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c₂) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hR' (by gcongr)
    have hE2 : (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c₂) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hE' (by gcongr)
    have hO2 : (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c₂) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hO' (by gcongr)
    obtain ⟨a, d, M, hd, hM, hsub, hlen, hinc⟩ :=
      h2 N S hN16 hSsub hfree hSpos (lt_of_not_ge hdens) (hmono.trans hexp) hL2 hR2 hE2 hO2
    refine ⟨a, d, M, hd, hM, hsub, ?_, ?_⟩
    · exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hmono) hlen
    · exact le_trans (by gcongr) hinc

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
