import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1
-- Credit: @drdedge

/-! Extremal low-incidence dichotomy and midpoint-to-3-AP bijection for `r 4 n`. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4

private theorem r4_positive {n : ℕ} (hn : 0 < n) : 0 < Erdos142.r 4 n := by
  have hs : ({1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    simpa using (show 1 ≤ n by omega)
  have hf : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    refine OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
      (V := {1}) (by decide : 1 < 4) ?_
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp_all <;> omega
  have hp : 1 ≤ Erdos142.r 4 n := by
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro m ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · exact ⟨{1}, hs, hf, by simp⟩
  omega

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n →
    ((S ×ˢ S).filter (fun (u, v) => ∃ w ∈ S, u + v = 2 * w)).card =
      S.card + 2 * ((S ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card

def H2 : Prop :=
  ∃ η α K : ℝ, 0 ≤ η ∧ 0 ≤ α ∧ η + 2 * Real.sqrt (2 * α) < 1 / 2 ∧ 0 < K ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ S₀ : Finset ℕ, S₀ ⊆ Finset.Icc 1 n → (S₀ : Set ℕ).IsAPOfLengthFree 4 →
        S₀.card = Erdos142.r 4 n →
        (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2) <
          max (2 : ℝ) (((S₀.card + 2 * ((S₀ ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S₀ ∧ p.1 + 2 * p.2 ∈ S₀)).card : ℕ) : ℝ) / S₀.card)) →
      ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.Icc 1 n ∧
        (A : Set ℕ).IsAPOfLengthFree 4 ∧ (Erdos142.r 4 n : ℝ) * (((Erdos142.r 3 n : ℝ) / n)) ^ η ≤ K * A.card ∧
        max (2 : ℝ) (((A.card + 2 * ((A ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card : ℕ) : ℝ) / A.card) ≤
          (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.H1 := by
  intro h1 h2
  rcases h2 with ⟨η, α, K, hη, hα, hgain, hK, hcores⟩
  refine ⟨η, α, max K 1, hη, hα, hgain, lt_of_lt_of_le (by norm_num) (le_max_right K 1), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hcores] with n hn hcore
  by_cases hlow :
      ∃ S₀ : Finset ℕ, S₀ ⊆ Finset.Icc 1 n ∧ (S₀ : Set ℕ).IsAPOfLengthFree 4 ∧
        S₀.card = Erdos142.r 4 n ∧
        max (2 : ℝ) (((((S₀ ×ˢ S₀).filter (fun (u, v) => ∃ w ∈ S₀, u + v = 2 * w)).card : ℝ)) / S₀.card) ≤
          (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2)
  · rcases hlow with ⟨S₀, hS₀, hf, hcard, hbound⟩
    have hr4pos : 0 < Erdos142.r 4 n := r4_positive hn
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hρ_nonneg : 0 ≤ (Erdos142.r 3 n : ℝ) / n :=
      div_nonneg (Nat.cast_nonneg _) hn_posR.le
    have hρ_le_one : (Erdos142.r 3 n : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_posR]
      exact Nat.cast_le.mpr (r_le_length 3 n)
    have hrpow_le : ((Erdos142.r 3 n : ℝ) / n) ^ η ≤ 1 :=
      Real.rpow_le_one hρ_nonneg hρ_le_one hη
    have hr4_nonneg : (0 : ℝ) ≤ (Erdos142.r 4 n : ℝ) := Nat.cast_nonneg _
    have hprod_le : (Erdos142.r 4 n : ℝ) * (((Erdos142.r 3 n : ℝ) / n)) ^ η ≤ (S₀.card : ℝ) := by
      calc (Erdos142.r 4 n : ℝ) * (((Erdos142.r 3 n : ℝ) / n)) ^ η
          ≤ (Erdos142.r 4 n : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow_le hr4_nonneg
        _ = (S₀.card : ℝ) := by rw [mul_one, hcard]
    have hS₀_le : (S₀.card : ℝ) ≤ max K 1 * S₀.card := by
      calc (S₀.card : ℝ) = 1 * S₀.card := (one_mul _).symm
        _ ≤ max K 1 * S₀.card := mul_le_mul_of_nonneg_right (le_max_right K 1) (Nat.cast_nonneg _)
    exact ⟨S₀, hS₀_ne, hS₀, hf, hprod_le.trans hS₀_le, hbound⟩
  · push Not at hlow
    have hhip :
        ∀ S₀ : Finset ℕ, S₀ ⊆ Finset.Icc 1 n → (S₀ : Set ℕ).IsAPOfLengthFree 4 →
          S₀.card = Erdos142.r 4 n →
          (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2) <
            max (2 : ℝ) (((S₀.card + 2 * ((S₀ ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S₀ ∧ p.1 + 2 * p.2 ∈ S₀)).card : ℕ) : ℝ) / S₀.card) := by
      intro S₀ hS₀ hf hcard
      rw [← h1 n S₀ hS₀]
      exact hlow S₀ hS₀ hf hcard
    rcases hcore hhip with ⟨A, hAne, hA, hAf, hAsize, hAinc⟩
    have hAsize' : (Erdos142.r 4 n : ℝ) * (((Erdos142.r 3 n : ℝ) / n)) ^ η ≤ max K 1 * A.card :=
      hAsize.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Nat.cast_nonneg _))
    have hAinc' :
        max (2 : ℝ) (((((A ×ˢ A).filter (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card : ℝ)) / A.card) ≤
          (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2) := by
      simpa only [← h1 n A hA] using hAinc
    exact ⟨A, hAne, hA, hAf, hAsize', hAinc'⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1
