import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1

open Erdos142 Real

/-- The extremal shell density contracts on halving the
shell index, up to a power saving error. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 →
    ∃ (u : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
        ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
          u j * (2 : ℝ) ^ j) ∧
      (∀ j : ℕ, ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
        u j * (2 : ℝ) ^ j = ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ)) ∧
      ∀ j : ℕ, 0 < j →
        u j ≤ u (j / 2) / (2 : ℝ) ^ (2 + 2 * δ) +
          C / ((j : ℝ) + 1) ^ (1 + 2 * δ)

/-- Iterating a contraction with polynomial forcing preserves the
forcing exponent when the contraction beats the scale change. -/
def H2 : Prop :=
  ∀ (p C : ℝ) (u : ℕ → ℝ), 0 < p → 0 ≤ C →
    (∀ j : ℕ, 0 < j → u j ≤ u (j / 2) / (2 : ℝ) ^ (1 + p) +
      C / ((j : ℝ) + 1) ^ p) →
    ∀ j : ℕ, u j ≤ max (u 0) (2 * C) / ((j : ℝ) + 1) ^ p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1.H1 := by
  rintro ⟨δ, hδ, h⟩ iter
  refine ⟨δ, hδ, ?_⟩
  intro k hk hm
  obtain ⟨u, C, hC, hcard, _, hrec⟩ := h k hk hm
  have he : (1 : ℝ) + (1 + 2 * δ) = 2 + 2 * δ := by ring
  have hub := iter (1 + 2 * δ) C u (by linarith) hC (by simpa only [he] using hrec)
  refine ⟨max (u 0) (2 * C), ?_⟩
  intro A hA j
  calc
    _ ≤ u j * (2 : ℝ) ^ j := hcard A hA j
    _ ≤ _ := by
      have hm' := mul_le_mul_of_nonneg_right (hub j) (show 0 ≤ (2 : ℝ) ^ j by positivity)
      simpa only [div_mul_eq_mul_div] using hm'

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1
