import Mathlib

/-!
# Convex hulls of quasi-convex sets in proper CAT(0) spaces

Source: https://mathoverflow.net/questions/205815
-- Credit: @max-otc

Claim (asked by Devin Murray; refuted in the answers via Ancona's examples): if `A` is a
quasi-convex subset of a proper CAT(0) space `X`, then `Hull(A)`, the intersection of all
convex sets containing `A`, lies in some bounded neighborhood of `A`.

Conventions:
* A geodesic from `x` to `y` is a map `γ : ℝ → X` with `γ 0 = x`, `γ (dist x y) = y`, and
  `dist (γ s) (γ t) = |s - t|` for `s, t ∈ [0, dist x y]`.
* `X` is CAT(0) if it is geodesic and satisfies the Bruhat–Tits CN inequality at midpoints.
  This is equivalent to the CAT(0) condition for geodesic spaces.
* `A` is quasi-convex if there is `d` such that every geodesic between two points of `A`
  lies in the closed `d`-neighborhood of `A`.
* A set `C` is convex if it contains every geodesic between any two of its points.
* The conclusion is that there is `r` such that every point of `Hull(A)` is within distance
  `r` of some point of `A`.
-/

namespace OMA.S_mo_205815

/-- `γ` is a geodesic segment from `x` to `y`. -/
def IsGeodesicSeg {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- CAT(0): geodesic, and the CN inequality holds at midpoints. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSeg x y γ) ∧
  (∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4)

/-- `A` is quasi-convex with constant `d`. -/
def IsQuasiConvex {X : Type*} [MetricSpace X] (A : Set X) (d : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ γ : ℝ → X, IsGeodesicSeg x y γ →
    ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), ∃ a ∈ A, dist (γ t) a ≤ d

/-- `C` is convex: it contains all geodesics between its points. -/
def IsConvexSet {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : ℝ → X, IsGeodesicSeg x y γ →
    ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), γ t ∈ C

/-- The convex hull: the intersection of all convex sets containing `A`. -/
def hull {X : Type*} [MetricSpace X] (A : Set X) : Set X :=
  ⋂₀ {C : Set X | IsConvexSet C ∧ A ⊆ C}

theorem main :
    ∀ (X : Type) [MetricSpace X] [ProperSpace X], IsCAT0 X →
      ∀ A : Set X, (∃ d : ℝ, IsQuasiConvex A d) →
        ∃ r : ℝ, ∀ p ∈ hull A, ∃ a ∈ A, dist p a ≤ r := by
  sorry

end OMA.S_mo_205815
