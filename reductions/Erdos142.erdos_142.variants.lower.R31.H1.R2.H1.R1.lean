import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1

open Erdos142 Finset

/-- The quantitative progression bound on one dyadic block, weakened to
quadratic decay in the block index. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Finset ℕ), (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) / (2 : ℝ) ^ j ≤
        C / (j + 1) - C / (j + 2)

/-- A decreasing potential bounds the harmonic mass beyond a dyadic cutoff
when its successive drops pay for the normalized block counts. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (u : ℕ → ℝ) (m : ℕ), (∀ j, 0 ≤ u j) →
    (∀ a ∈ A, 2 ^ m ≤ a) →
    (∀ j ≥ m, ((A ∩ Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) / (2 : ℝ) ^ j ≤
      u j - u (j + 1)) →
    ∑ a ∈ A, (a : ℝ)⁻¹ ≤ u m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2.H1 := by
  intro hdensity hsum k hk he ε hε
  obtain ⟨C, hC, hblock⟩ := hdensity k hk he
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  refine ⟨m, fun A hA hf => ?_⟩
  have h := hsum A (fun j => C / (j + 1)) m (fun j => by positivity) hA
    (fun j _ => by convert hblock A hf j using 1 <;> push_cast <;> ring_nf)
  apply lt_of_le_of_lt h
  apply (div_lt_iff₀ (by positivity)).2
  have := (div_lt_iff₀ hε).1 hm
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1
