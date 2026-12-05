import Mathlib

/-!
# Finite approximations to the Kuratowski/Fréchet embedding

Source: https://mathoverflow.net/questions/417185

The question asks whether finite, minimum-cardinality ball covers of a compact metric
space yield distance-coordinate maps converging uniformly to the based Fréchet map.

Formalization notes

* `IsNet r s` means the open balls of radius `r` about the points of `s` cover the space.
  The cardinality comparison is with all finite covers at the same radius. The source
  explicitly asks about compact spaces with doubling optional.
* The radius at index `n` is `1 / (n + 1)`, enumerating the positive indices of the
  source radii. This avoids the undefined radius at zero.
* The sampled map has coordinates indexed by the net, while the full map has coordinates
  indexed by the space. Pull back the sampled map along a retraction onto the net,
  assigning each point a sample within the covering radius and fixing the samples.
  Pullback preserves the supremum norm and retains every prescribed sampled coordinate.
  The last condition is the uniform error criterion over both the input and the coordinate.
-/

namespace OMA.S_mo_417185

def IsNet {X : Type*} [MetricSpace X] (r : ℝ) (s : Finset X) : Prop :=
  ∀ y : X, ∃ z ∈ s, dist y z < r

def distanceCoordinate {X : Type*} [MetricSpace X] (base x y : X) : ℝ :=
  dist x y - dist y base

theorem main : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (base : X),
    ∃ (s : ℕ → Finset X) (sample : ∀ n, X → ↥(s n : Set X)),
      (∀ n : ℕ, IsNet (1 / (n + 1 : ℝ)) (s n)) ∧
      (∀ (n : ℕ) (t : Finset X), IsNet (1 / (n + 1 : ℝ)) t → (s n).card ≤ t.card) ∧
      (∀ n (z : ↥(s n : Set X)), sample n z = z) ∧
      (∀ n y, dist y (sample n y : X) < 1 / (n + 1 : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X,
        |distanceCoordinate base x (sample n y) - distanceCoordinate base x y| < ε := by
  sorry

end OMA.S_mo_417185
