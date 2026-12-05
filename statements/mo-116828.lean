import Mathlib

/-!
# Existence of non-trivial affine functions on Hadamard spaces

Source: https://mathoverflow.net/questions/116828 (user25235, 19 December 2012).
Credit: @Andyi955

Let `X` be a Hadamard space (a complete CAT(0) geodesic metric space). Any two points `x` and `y`
of `X` have a unique metric midpoint `m = m(x, y)`. A function `f : X → ℝ` is called affine
(midpoint-affine) if `f (m(x', y')) = (f x' + f y') / 2` for all `x', y' ∈ X`.

The question asks whether for every Hadamard space `X` and any two distinct points `x, y ∈ X`,
there exists an affine function `f : X → ℝ` with `f x ≠ f y`.

## Encoding

* A metric space `X` is a Hadamard space (`IsHadamardSpace X`) if it is complete (`CompleteSpace X`)
  and every pair of points `x, y : X` is joined by a constant-speed geodesic `γ : ℝ → X` on `[0, 1]`
  satisfying the Euclidean CAT(0) comparison inequality
  `dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2`
  for all `z : X` and `t ∈ Set.Icc (0 : ℝ) 1`. By the Euclidean law of cosines, the right-hand side
  is the squared distance in `ℝ²` from the comparison vertex to the `t`-point of the opposite side;
  setting `t = 1 / 2` yields the Bruhat-Tits CN inequality and uniqueness of the metric midpoint.
* `IsMidpoint x y m` expresses that `m` is a metric midpoint of `x` and `y`:
  `dist x m = dist x y / 2 ∧ dist y m = dist x y / 2`.
* `IsAffine f` expresses `∀ x' y' m, IsMidpoint x' y' m → f m = (f x' + f y') / 2`, which in a
  Hadamard space is equivalent to `∀ x' y', f (m(x', y')) = (f x' + f y') / 2`.
* Distinctness `x ≠ y` is included explicitly since `f x ≠ f y` is impossible when `x = y`.
-/

namespace OMA.S_mo_116828

/-- A metric space `X` is a Hadamard space (complete CAT(0) geodesic metric space) if it is complete
and every pair `x, y : X` is joined by a constant-speed geodesic on `[0, 1]` satisfying the CAT(0)
comparison inequality. -/
def IsHadamardSpace (X : Type*) [MetricSpace X] : Prop :=
  CompleteSpace X ∧
  ∀ x y : X, ∃ γ : ℝ → X,
    γ 0 = x ∧
    γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) ∧
    (∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2)

/-- `m` is a metric midpoint of `x` and `y`. In a Hadamard space every pair `(x, y)` has a unique
metric midpoint. -/
def IsMidpoint {X : Type*} [MetricSpace X] (x y m : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist y m = dist x y / 2

/-- A function `f : X → ℝ` is affine (midpoint-affine) if it sends every metric midpoint of `x'`
and `y'` to `(f x' + f y') / 2`. -/
def IsAffine {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x' y' m : X, IsMidpoint x' y' m → f m = (f x' + f y') / 2

/-- **MathOverflow #116828**: Does every Hadamard space `X` admit, for any two distinct points
`x, y : X`, an affine function `f : X → ℝ` with `f x ≠ f y`? -/
theorem main :
    ∀ (X : Type) [MetricSpace X],
      IsHadamardSpace X →
      ∀ x y : X, x ≠ y →
        ∃ f : X → ℝ, IsAffine f ∧ f x ≠ f y := by
  sorry

end OMA.S_mo_116828
