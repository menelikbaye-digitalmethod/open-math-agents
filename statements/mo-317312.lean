import Mathlib

/-!
# Second order necessary and sufficient conditions for convex nonsmooth optimization
[Source](https://mathoverflow.net/questions/317312)
-/

namespace OMA.S_mo_317312

/-- The constrained convex subdifferential `∂(f + ι_C)(x)` (which reduces to the standard
unconstrained subdifferential `∂f(x)` when `C = Set.univ`). -/
def constrainedSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {g | ∀ y ∈ C, f x + inner ℝ g (y - x) ≤ f y}

/-- Rockafellar's second subderivative `d²(f + ι_C)(x | g)(d)` of a (possibly nonsmooth) function `f`
constrained to `C` at `x` for subgradient `g` in direction `d`. When `d` lies outside the tangent
cone of `C` at `x`, the restricted filter is `⊥` and the `liminf` in `EReal` evaluates to `⊤`. -/
noncomputable def secondSubderiv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x g d : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.liminf
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (((f (x + p.1 • p.2) - f x - p.1 * inner ℝ g p.2) / (p.1 ^ 2 / 2) : ℝ) : EReal))
    ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
      Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C})

/-- Local quadratic growth of `f` on `C` at `x` (strong local optimality). -/
def HasQuadraticGrowthOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ α > 0, ∃ δ > 0, ∀ y ∈ C, ‖y - x‖ < δ → f x + (α / 2) * ‖y - x‖ ^ 2 ≤ f y

theorem main :
    ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (x : EuclideanSpace ℝ (Fin n)),
      x ∈ C → ConvexOn ℝ C f →
      (IsLocalMinOn f C x ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x) ∧
      (∀ g ∈ constrainedSubdiff f C x, ∀ d, (0 : EReal) ≤ secondSubderiv f C x g d) ∧
      (HasQuadraticGrowthOn f C x ↔
        ((0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x ∧
          ∀ d ≠ 0, (0 : EReal) < secondSubderiv f C x 0 d)) := by
  sorry

end OMA.S_mo_317312
