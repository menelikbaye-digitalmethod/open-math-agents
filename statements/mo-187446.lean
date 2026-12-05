import Mathlib

/-!
# Necessary conditions for optimality in Banach spaces

Source: https://mathoverflow.net/questions/187446
Credit: @Jeff Kenney

The question considers a convex minimization problem `min f(x)` over a closed convex
subset `C` of the non-negative cone `X` in a Banach space (such as `L^2`, `C(K)`, or
`L^∞`), with minimizer `x₀ ∈ C` and a unique supporting functional `y₀ ≠ 0` to `C` at
`x₀` (`∀ x ∈ C, y₀ x ≤ y₀ x₀`). It asks:
1. Does `x₀` also minimize `f` on the relaxed half-space `{x ∈ X | y₀ x ≤ y₀ x₀}`?
2. Does switching from `L^2` to `C(K)` or `L^∞` make the problem more tractable?

What is stated:
1. In any real normed space `E`, whenever `X ⊆ E` is convex with nonempty interior,
   `C ⊆ X` is convex, `x₀ ∈ C` minimizes a continuous convex functional `f : E → ℝ`
   on `C`, and `y₀ : StrongDual ℝ E` is a nonzero supporting functional to `C` at
   `x₀` that is unique up to positive scalar multiplication, `x₀` also minimizes `f`
   over all `x ∈ X` satisfying `y₀ x ≤ y₀ x₀`.
2. For any compact topological space `K`, the non-negative cone
   `{g : C(K, ℝ) | ∀ t, 0 ≤ g t}` in `C(K, ℝ)` is convex and has nonempty interior,
   directly witnessing why passing from `L^2` (whose non-negative cone has empty
   interior) to `C(K, ℝ)` makes Hahn-Banach separation apply on the cone itself.

Conventions:
* `E` and `K` live in `Type` (universe 0).
* Supporting hyperplane uniqueness is stated in the standard homogeneous form
  (unique up to a positive real scalar `c > 0`), since scaling `y₀` by `c > 0`
  leaves the supporting half-space `{x | y₀ x ≤ y₀ x₀}` unchanged.
-/

namespace OMA.S_mo_187446

/-- Supporting-hyperplane relaxation optimality in real normed spaces when the
domain `X` has nonempty interior, together with convexity and nonempty interior of
the non-negative cone in `C(K, ℝ)` for compact `K`. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (X C : Set E) (x₀ : E) (f : E → ℝ) (y₀ : StrongDual ℝ E),
      Convex ℝ X →
      (interior X).Nonempty →
      Convex ℝ C →
      C ⊆ X →
      x₀ ∈ C →
      ConvexOn ℝ X f →
      ContinuousOn f X →
      (∀ x ∈ C, f x₀ ≤ f x) →
      y₀ ≠ 0 →
      (∀ x ∈ C, y₀ x ≤ y₀ x₀) →
      (∀ y : StrongDual ℝ E, y ≠ 0 → (∀ x ∈ C, y x ≤ y x₀) →
        ∃ c : ℝ, 0 < c ∧ y = c • y₀) →
      ∀ x ∈ X, y₀ x ≤ y₀ x₀ → f x₀ ≤ f x) ∧
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K],
      Convex ℝ {g : C(K, ℝ) | ∀ t : K, 0 ≤ g t} ∧
        (interior {g : C(K, ℝ) | ∀ t : K, 0 ≤ g t}).Nonempty) := by
  sorry

end OMA.S_mo_187446
