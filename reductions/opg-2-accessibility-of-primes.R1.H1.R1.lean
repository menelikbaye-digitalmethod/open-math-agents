import OMAReductions.R_opg_2_accessibility_of_primes_R1

-- Reduction opg-2-accessibility-of-primes.R1.H1.R1 of step opg-2-accessibility-of-primes.R1.H1
-- Credit: @Oceanswave

/-!
# Half-Period Integer-Threshold Reduction of the Shifted-Primes van der Corput Property (`opg-2-accessibility-of-primes`)

Eliminates `ε : ℝ` and restricts the real frequency `θ : ℝ` to the half-period `[0, 1 / 2]` in
`OMA.R_opg_2_accessibility_of_primes_R1.H1` using 1-periodicity and even symmetry of
`Real.cos (2 * π * (p - 1) * θ)`, reducing the van der Corput cosine-polynomial property of
shifted primes `p - 1` equivalently to `-1 ≤ k * ∑ p ∈ F, w p * cos (2 π (p - 1) θ)` for
`1 ≤ k` and `θ ∈ [0, 1 / 2]`.
-/

namespace OMA.R_opg_2_accessibility_of_primes_R1_H1_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (k : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)) →
  (∀ ε : ℝ, 0 < ε →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (k : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

theorem main : H1 → H2 → OMA.R_opg_2_accessibility_of_primes_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_2_accessibility_of_primes_R1_H1_R1
