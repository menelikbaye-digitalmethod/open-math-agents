import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

/-!
# Reduction of step `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H1.R1.H1`: tail with uniform constants, plus a finite initial segment

The target is step `H1` of reduction `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H1.R1`. It has the shape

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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1_H1_R1



/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ k : ℕ,
      5 ≤ k →
      K₁ ≤ k →
      ∃ C₁ C₂ : ℝ,
      0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        let η : ℝ := δ ^ 2 ^ (k - 1)
        (∃ H_out : Finset (Fin (k - 4) → ZMod p),
          (η / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
          ∀ h' ∈ H_out,
            let F : ZMod p → ℝ := fun x =>
              ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
            ∃ (Γ : Finset (ZMod p × ZMod p)) (Λ : Finset (ZMod p)),
              (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤
                ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
              (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
              ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
                ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
                  (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ∧
              (Λ.card : ℝ) ≤ 256 / η ^ 4 ∧
              ∀ M : ℕ, 1 ≤ M → ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ) →
                ∃ q : ZMod p, q ≠ 0 ∧ ∀ j : ℕ, j ≤ M →
                  ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ c ∈ Γ, ∃ d ∈ Γ,
                    a.1 + b.1 - c.1 - d.1 = (j : ZMod p) * q) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ C₁ C₂ : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        let η : ℝ := δ ^ 2 ^ (k - 1)
        (∃ H_out : Finset (Fin (k - 4) → ZMod p),
          (η / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
          ∀ h' ∈ H_out,
            let F : ZMod p → ℝ := fun x =>
              ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
            ∃ (Γ : Finset (ZMod p × ZMod p)) (Λ : Finset (ZMod p)),
              (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤
                ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
              (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
              ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
                ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
                  (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ∧
              (Λ.card : ℝ) ≤ 256 / η ^ 4 ∧
              ∀ M : ℕ, 1 ≤ M → ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ) →
                ∃ q : ZMod p, q ≠ 0 ∧ ∀ j : ℕ, j ≤ M →
                  ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ c ∈ Γ, ∃ d ∈ Γ,
                    a.1 + b.1 - c.1 - d.1 = (j : ZMod p) * q) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hk1
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨C₁, C₂, htail⟩ := h2 K₁
  by_cases hle : k ≤ K₁
  · exact ⟨C₁, C₂, htail k hk1 hle⟩
  · exact hK k hk1 (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1_H1_R1
