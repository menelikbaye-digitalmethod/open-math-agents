import Mathlib

/-!
# Osculating ellipsoids (MathOverflow 219837)

Source: https://mathoverflow.net/questions/219837
-- Credit: @max-otc

Question: let `K` be a smooth, origin-symmetric, strictly convex body in `n`-dimensional
Euclidean space. At every boundary point `x` there is an origin-symmetric ellipsoid `E_x`
touching `K` at `x` to second order (the osculating ellipsoid at `x`). Let
`F = {E_x : x ∈ ∂K}` and `G = {T E : E ∈ F, T ∈ SL(n)}`. Is it true that there exists
`𝓔 ∈ G` with `𝓔 ⊆ K`?

Conventions:
* The body `K = {y | f y ≤ 1}` is given by its gauge `f`. `f` is smooth (`C^∞`) away from `0`,
  positive away from `0`, even and positively homogeneous (`f (c • y) = |c| * f y`), subadditive
  (so `K` is convex and origin-symmetric) and strictly convex (the midpoint of two distinct
  points of `K` has `f < 1`). The boundary is `{f = 1}`.
* An origin-symmetric ellipsoid is `{y | y ⬝ A y ≤ 1}` with `A` a positive definite matrix.
* It osculates `K` at the boundary point `x` (second-order contact) when
  `f y ^ 2 - y ⬝ A y = o(‖y - x‖ ^ 2)` as `y → x`.
* As in the question, every boundary point is assumed to have an osculating ellipsoid.
* `T E ⊆ K` means: for every `y` in `E`, `T y ∈ K`, where `T` is a real matrix of determinant `1`.
-/

namespace OMA.S_mo_219837

/-- The quadratic form `y ↦ yᵀ A y`. -/
def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  y ⬝ᵥ A.mulVec y

/-- The origin-symmetric ellipsoid `{y | yᵀ A y ≤ 1}` (with `A` positive definite) osculates
`{f ≤ 1}` at `x` to second order. -/
def IsOsculating {n : ℕ} (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  A.PosDef ∧
    Asymptotics.IsLittleO (nhds x) (fun y => f y ^ 2 - quad A y) (fun y => ‖y - x‖ ^ 2)

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → ℝ) → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ →
    (∀ y, y ≠ 0 → 0 < f y) →
    f 0 = 0 →
    (∀ (c : ℝ) (y : Fin n → ℝ), f (c • y) = |c| * f y) →
    (∀ x y : Fin n → ℝ, f (x + y) ≤ f x + f y) →
    (∀ x y : Fin n → ℝ, f x ≤ 1 → f y ≤ 1 → x ≠ y → f ((1 / 2 : ℝ) • (x + y)) < 1) →
    (∀ x : Fin n → ℝ, f x = 1 → ∃ A : Matrix (Fin n) (Fin n) ℝ, IsOsculating f A x) →
    ∃ x : Fin n → ℝ, f x = 1 ∧ ∃ A : Matrix (Fin n) (Fin n) ℝ, IsOsculating f A x ∧
      ∃ T : Matrix.SpecialLinearGroup (Fin n) ℝ,
        ∀ y : Fin n → ℝ, quad A y ≤ 1 → f ((T : Matrix (Fin n) (Fin n) ℝ).mulVec y) ≤ 1 := by
  sorry

end OMA.S_mo_219837
