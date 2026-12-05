import Mathlib

namespace OMA.S_mo_445049

def law {X : Type*} (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ HasSum p 1

noncomputable def output {X Y : Type*} (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ :=
  ∑' x, p x * K x y

noncomputable def informationTerm {X Y : Type*} (p : X → ℝ) (K : X → Y → ℝ)
    (z : X × Y) : ℝ :=
  p z.1 * K z.1 z.2 * (Real.log (K z.1 z.2) - Real.log (output p K z.2))

open scoped ENNReal NNReal

noncomputable def mutualInformation {X Y : Type*} (p : X → ℝ) (K : X → Y → ℝ) : ℝ≥0∞ := by
  classical
  exact if Summable (informationTerm p K) then ENNReal.ofReal (∑' z, informationTerm p K z) else ⊤

def boundsGap (δ : ℝ) (B : ℝ≥0) : Prop :=
  ∀ (X Y : Type) [Countable X] [Countable Y]
    (p q : X → ℝ) (K : X → Y → ℝ),
    law p → law q → (∀ x, law (K x)) →
    (∑' x, |p x - q x|) / 2 < δ →
    mutualInformation q K ≤ mutualInformation p K + B

theorem main : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ≥0, boundsGap δ B := by
  sorry

end OMA.S_mo_445049
