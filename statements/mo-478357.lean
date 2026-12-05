import Mathlib

namespace OMA.S_mo_478357

open MeasureTheory

def boundedChange {n : ℕ} {A : Fin n → Type} (X : (∀ i, A i) → ℝ) (c : ℝ) :=
  ∀ (x y : ∀ i, A i) (j : Fin n), (∀ i, i ≠ j → x i = y i) → |X x - X y| ≤ c

def certifiable {n : ℕ} {A : Fin n → Type} (X : (∀ i, A i) → ℝ) (r : ℝ) :=
  ∀ x (s : ℝ), 0 ≤ s → s ≤ X x → ∃ J : Finset (Fin n), (J.card : ℝ) ≤ r*s ∧
    ∀ y, (∀ j ∈ J, y j = x j) → s ≤ X y

theorem main : ∀ (n : ℕ) (A : Fin n → Type) [∀ i, MeasurableSpace (A i)]
    (μ : (i : Fin n) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (∀ i, A i) → ℝ), Measurable X → Integrable X (Measure.pi μ) →
    (∀ x, 0 ≤ X x) → (∃ x, X x ≠ 0) →
    ∀ (c r : ℝ), 0 < c → 0 < r → boundedChange X c → certifiable X r →
    ∀ t : ℝ, 0 ≤ t →
    let m := ∫ x, X x ∂Measure.pi μ
    (Measure.pi μ).real {x | t + 60*c*Real.sqrt (r*m) < |X x - m|} ≤
      4 * Real.exp (-(t^2)/(8*c^2*r*m)) := by
  sorry

end OMA.S_mo_478357
