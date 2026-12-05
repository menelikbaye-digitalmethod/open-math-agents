import Mathlib

/-!
# Spaces admitting geodesic tilings

Source: https://mathoverflow.net/questions/486040
Credit: @harryxo

Which compact uniquely geodesic intrinsic metric spaces admit an
`(η, N)`-tiling as defined in the question?

Formalization notes
* A geodesic is parametrized on the unit interval at constant speed. Existence
  of such a geodesic between each pair of points gives the intrinsic metric.
* The question asks which spaces admit a mixing function and a tiling. The
  quantifier over mixing functions requires uniform continuity in the weights
  for each tuple of points, and the stipulated vertex values.
* The tiles have distinct vertices within each tuple. The relative interior
  uses the image of the weights with all coordinates strictly between zero and
  one, as in the question.
* For one vertex, the criterion is finiteness. For at least two vertices,
  the criterion is that the space contains the required number of distinct
  points. Metric spaces in the classification are nonempty.
-/

namespace OMA.S_mo_486040

open Set

def IsConstantSpeedGeodesic {X : Type*} [MetricSpace X] (x y : X)
    (c : unitInterval → X) : Prop :=
  c 0 = x ∧ c 1 = y ∧
    ∀ s t, dist (c s) (c t) = dist s t * dist x y

def vertex {n : ℕ} (i : Fin n) : stdSimplex ℝ (Fin n) :=
  ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

def AdmitsTiling (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∃ η : stdSimplex ℝ (Fin n) → (Fin n → X) → X,
    (∀ x, UniformContinuous fun w => η w x) ∧
    (∀ x i, η (vertex i) x = x i) ∧
    ∃ (m : ℕ) (tiles : Fin m → Fin n → X),
      (∀ j, Function.Injective (tiles j)) ∧
      (∀ a : X, ∃ j w, η w (tiles j) = a) ∧
      (∀ j k, j ≠ k →
        Disjoint
          ((fun w => η w (tiles j)) '' {w | ∀ i, 0 < w.val i ∧ w.val i < 1})
          ((fun w => η w (tiles k)) '' {w | ∀ i, 0 < w.val i ∧ w.val i < 1}))

theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] (n : ℕ),
    0 < n →
    (∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c) →
    (AdmitsTiling X n ↔ if n = 1 then Finite X else Nonempty (Fin n ↪ X)) := by
  sorry

end OMA.S_mo_486040
