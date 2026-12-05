import Mathlib

/-!
# The Goldstein residual controls the gradient, and the linear radius obstruction

Source: https://arxiv.org/abs/2610.00275, Lemma 6.4 and the instance in the proof of
Proposition 4.3 (Haihan Zhang, Wendao Wu, Chenheng Zhang, Yanyi Li, Chunyuan Zheng, Cong Fang,
Haoxuan Li, Zhouchen Lin, "Joint Lower Bounds for Zeroth-Order Nonconvex Optimization on
Euclidean Balls")

For `f : ℝ^d → ℝ` the Goldstein `δ`-subdifferential at `x` is the closed convex hull of the
Clarke subdifferentials at the points `y` with `‖y - x‖ ≤ δ`, and the Goldstein residual
`G_δ(f, x)` is the Euclidean distance from `0` to that set.

* Lemma 6.4: if `f` is `C¹` and its gradient is `H`-Lipschitz, then for every `x` and `δ > 0`,
  `‖∇f(x)‖ ≤ G_δ(f, x) + H δ`.
* Proposition 4.3 (radius obstruction), the instance: if `L₀ > ε > 0` and `0 < R < Δ/ε`, then
  for every centre `x₀` and every `δ > 0` there is an objective on `ℝ^d` (`d ≥ 1`; the paper
  takes the linear `f(x) = -a⟨e₁, x - x₀⟩` with `ε < a ≤ min(L₀, Δ/R)`) which is `L₀`-Lipschitz,
  has gap `f(x₀) - f(x) ≤ Δ` over the query ball `B(x₀, R)`, is `C¹` with `H`-Lipschitz gradient
  for every `H > 0`, and whose Goldstein residual and gradient norm both exceed `ε` at every
  point, so no point is a successful output.

Modelling notes. Both results concern `C¹` objectives, for which the Clarke subdifferential at
`y` is the singleton `{∇f(y)}`; accordingly `goldstein` below is the closed convex hull of the
gradients over the closed `δ`-ball. The Lipschitz constant `H` of the gradient is a nonnegative
real. The paper phrases Proposition 4.3 as the minimax zeroth-order query complexity being
`+∞`; that complexity (a quantity over all randomized query algorithms and stochastic oracles)
is not formalized here. What is stated is the deterministic hard instance that the paper's
proof exhibits, with all the properties the proof uses. The joint lower bounds that are the
paper's main results are not stated.
-/

namespace OMA.S_arxiv_2610_00275

/-- The Goldstein `δ`-subdifferential of a `C¹` function `f` at `x`: the closed convex hull of
the gradients `∇f(y)` over the points `y` with `‖y - x‖ ≤ δ`. -/
noncomputable def goldstein {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (convexHull ℝ (gradient f '' Metric.closedBall x δ))

/-- The Goldstein residual `G_δ(f, x) = dist(0, ∂_δ f(x))`. -/
noncomputable def goldsteinResidual {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist 0 (goldstein f δ x)

/-- Lemma 6.4, and the linear instance behind Proposition 4.3. -/
theorem main :
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (H δ : ℝ), ContDiff ℝ 1 f → 0 ≤ H →
      (∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖) → 0 < δ →
      ∀ x, ‖gradient f x‖ ≤ goldsteinResidual f δ x + H * δ) ∧
    (∀ (d : ℕ) (L₀ ε Δ R δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)), 0 < d → 0 < ε → ε < L₀ →
      0 < R → R < Δ / ε → 0 < δ →
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 1 f ∧
        (∀ H : ℝ, 0 < H → ∀ x y, ‖gradient f x - gradient f y‖ ≤ H * ‖x - y‖) ∧
        (∀ x y, |f x - f y| ≤ L₀ * ‖x - y‖) ∧
        (∀ x ∈ Metric.closedBall x₀ R, f x₀ - f x ≤ Δ) ∧
        ∀ x, ε < goldsteinResidual f δ x ∧ ε < ‖gradient f x‖) := by
  sorry

end OMA.S_arxiv_2610_00275
