import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of step `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1.H1`: tail with uniform constants, plus a finite initial segment

The target is step `H1` of reduction `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1`. It has the shape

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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Real

/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k : ℕ,
      5 ≤ k →
      K₁ ≤ k →
      ∃ C c ε : ℝ,
      0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η₀ : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) / 2
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ H_out : Finset (Fin (k - 4) → ZMod p),
        η₀ * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
        ∀ h' ∈ H_out,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
            (∀ h ∈ H, (η₀ / 2) * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
            (η₀ ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
            let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
            ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
              (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
              ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ C c ε : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η₀ : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) / 2
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ H_out : Finset (Fin (k - 4) → ZMod p),
        η₀ * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
        ∀ h' ∈ H_out,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
            (∀ h ∈ H, (η₀ / 2) * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
            (η₀ ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
            let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
            ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
              (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
              ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hk1
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨C, c, ε, htail⟩ := h2 K₁
  by_cases hle : k ≤ K₁
  · exact ⟨C, c, ε, htail k hk1 hle⟩
  · exact hK k hk1 (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
