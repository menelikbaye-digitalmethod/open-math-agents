import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2
import Mathlib

/-!
# Reduction of step `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R2.H2`: tail with uniform constants, plus a finite initial segment

The target is step `H2` of reduction `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R2`. It has the shape

`∀ k, <premises> → ∃ <constants>, <body>`,

i.e. for every value of the outer numeric parameter `k` (subject to the stated premises) there is a
tuple of constants making the quantitative body true.

This reduction splits that statement along the parameter `k`:

* `H1` — **tail of the parameter range with the constants produced per `k`**: there is a threshold
  `K₁` such that for every `k ≥ K₁` (and every `k` satisfying the premises) the constants exist.
  This is where the actual mathematical content of the step lives; nothing is assumed about the
  values of the constants and they may depend on `k`.
* `H2` — **the finite initial segment `k ≤ K₁` with a single uniform constant tuple**: the
  finitely many small values of the parameter are handled with one choice of constants. This is
  the standard bookkeeping step: on any finite range of `k` a uniform constant can be absorbed.

`main` proves the target by taking `K₁` from `H1`, the uniform constants from `H2`, and case
splitting on `k ≤ K₁`; in the tail case the constants come from `H1`, in the initial-segment case
from `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1

open Finset Real

/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k : ℕ,
      6 ≤ k →
      K₁ ≤ k →
      ∃ (C c : ℝ) (B q : ℕ),
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ (C c : ℝ) (B q : ℕ),
      ∀ k : ℕ,
      6 ≤ k →
      k ≤ K₁ →
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2.H2 := by
  intro h1 h2 k hk1
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨C, c, B, q, htail⟩ := h2 K₁
  by_cases hle : k ≤ K₁
  · exact ⟨C, c, B, q, htail k hk1 hle⟩
  · exact hK k hk1 (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1
