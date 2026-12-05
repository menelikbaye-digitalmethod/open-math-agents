import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1
import Mathlib

/-!
# Reduction of step `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R1.H2`: tail with uniform constants, plus a finite initial segment

The target is step `H2` of reduction `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R1`. It has the shape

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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H2_R1

open Filter Real

/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k : ℕ,
      6 ≤ k →
      K₁ ≤ k →
      ∃ (α ν c L K₀ T₀ B₀ : ℝ),
      0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T₀ < p → B₀ ≤ Real.log (Real.log (N : ℝ)) - K₀ * p ^ (1 - (ν - α) / 2) →
          ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧ M < N ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
            let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
            let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧ u + c * p ^ ν ≤ p ∧
              Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ (α ν c L K₀ T₀ B₀ : ℝ),
      ∀ k : ℕ,
      6 ≤ k →
      k ≤ K₁ →
      0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T₀ < p → B₀ ≤ Real.log (Real.log (N : ℝ)) - K₀ * p ^ (1 - (ν - α) / 2) →
          ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧ M < N ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
            let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
            let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧ u + c * p ^ ν ≤ p ∧
              Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1.H2 := by
  intro h1 h2 k hk1
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨α, ν, c, L, K₀, T₀, B₀, htail⟩ := h2 K₁
  by_cases hle : k ≤ K₁
  · exact ⟨α, ν, c, L, K₀, T₀, B₀, htail k hk1 hle⟩
  · exact hK k hk1 (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H2_R1
