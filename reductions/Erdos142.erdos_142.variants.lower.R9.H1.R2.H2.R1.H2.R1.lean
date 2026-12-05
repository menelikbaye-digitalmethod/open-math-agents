import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1

open Erdos142 Filter

/-- Uniform bound for finite reciprocal sums in the fixed-length
Erdős arithmetic progression problem. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ B : Finset ℕ,
    (B : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ B, (n : ℝ)⁻¹ ≤ C

/-- Separated-block gluing. From arbitrarily remote heavy finite sets,
one can accumulate arbitrarily large mass while preserving freeness.
For the gluing, thin each block by a fixed finite coloring of logarithmic
size so that two retained elements cannot have ratio close to two.
This excludes a progression with just one point in the earlier blocks. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ →
    (∀ L : ℕ, ∃ A : Finset ℕ, (∀ n ∈ A, L ≤ n) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ δ < ∑ n ∈ A, (n : ℝ)⁻¹) →
    ∀ M : ℝ, ∃ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k ∧
      M < ∑ n ∈ B, (n : ℝ)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1.H2 := by
  intro bound glue k hk δ hδ
  obtain ⟨C, hC⟩ := bound k hk
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  have remote : ∀ L : ℕ, ∃ A : Finset ℕ, (∀ n ∈ A, L ≤ n) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ δ < ∑ n ∈ A, (n : ℝ)⁻¹ := by
    intro L
    obtain ⟨j, hj, A, hA, hf, hw⟩ := h (2 * L)
    refine ⟨A, ?_, hf, hw⟩
    intro n hn
    have hs := (Finset.mem_Icc.mp (hA hn)).1
    have hp : j / 2 < 2 ^ (j / 2) := Nat.lt_two_pow_self
    omega
  obtain ⟨B, hf, hw⟩ := glue k hk δ hδ remote C
  exact (not_lt_of_ge (hC B hf)) hw

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1
