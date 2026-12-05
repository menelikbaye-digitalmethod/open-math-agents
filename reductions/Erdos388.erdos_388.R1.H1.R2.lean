import OMAReductions.R_Erdos388_erdos_388_R1

-- Reduction Erdos388.erdos_388.R1.H1.R2 of step Erdos388.erdos_388.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Erdős 388, fixed lengths (R1.H1): divisible vs non-divisible length dichotomy

For fixed lengths `k₁, k₂ > 3`, the equal-products equation
`∏_{i=1}^{k₁} (m₁ + i) = ∏_{j=1}^{k₂} (m₂ + j)` (with disjoint blocks `m₁ + k₁ ≤ m₂`)
splits along whether `k₂ ∣ k₁`, matching the Beukers–Shorey–Tijdeman / Bilu–Tichy dichotomy:

* `H1` (divisible lengths, `k₂ ∣ k₁`): the degree of the lower-block polynomial is a multiple
  of the upper-block degree (`k₁ = d * k₂`), the Runge-type regime where polynomial root
  extraction / asymptotic substitution applies.
* `H2` (non-divisible lengths, `¬ (k₂ ∣ k₁)`): the degree ratio is non-integral, ruling out
  polynomial composition and placing the curve in the irreducibility / Siegel–Bilu–Tichy regime.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R2

/-- Divisible-length (Runge-type) case: `k₂ ∣ k₁`. -/
def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → k₂ ∣ k₁ →
    {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)}.Finite

/-- Non-divisible-length (Bilu–Tichy / Siegel) case: `¬ (k₂ ∣ k₁)`. -/
def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → ¬ (k₂ ∣ k₁) →
    {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos388_erdos_388_R1.H1
  intro k₁ k₂ hk₁ hk₂
  by_cases hdvd : k₂ ∣ k₁
  · exact h1 k₁ k₂ hk₁ hk₂ hdvd
  · exact h2 k₁ k₂ hk₁ hk₂ hdvd

end OMA.R_Erdos388_erdos_388_R1_H1_R2
