import Mathlib

namespace OMA.S_mo_414824

open MeasureTheory

def HajlaszW {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) (u : X → ℝ) : Prop :=
  Integrable u μ ∧ ∃ g : X → ℝ, Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧
    ∃ N : Set X, μ N = 0 ∧ ∀ x ∉ N, ∀ y ∉ N,
      dist (u x) (u y) ≤ (g x + g y) * dist x y ^ s

/-- Factorization of metric space-valued maps through vector-valued Sobolev spaces.
Source: https://mathoverflow.net/questions/414824

On a finite measure source, consider a Borel map whose values belong to a finite
list and whose distinct fibers are uniformly separated. Distance coordinates
in the max norm give a nonexpansive decoder. In fact the encoder preserves all
image distances, thus retaining the precise metric regularity of the map. -/
theorem main :
  ∀ (X Y : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (s δ : ℝ) (f : X → Y)
    (k : ℕ) (a : Fin k → Y),
    0 < s → 0 < δ → Measurable f → (∀ x, ∃ i, f x = a i) →
    (∀ x y, f x ≠ f y → δ ≤ dist x y) →
    ∃ (u : X → (Fin k → ℝ)) (v : Set.range u → Y),
      Measurable u ∧ (∀ i, HajlaszW μ s (fun x => u x i)) ∧
      (∀ x y, dist (u x) (u y) = dist (f x) (f y)) ∧
      LipschitzWith 1 v ∧ ∀ x, v (Set.rangeFactorization u x) = f x := by sorry

end OMA.S_mo_414824
