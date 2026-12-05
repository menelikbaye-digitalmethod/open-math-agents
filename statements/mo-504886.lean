import Mathlib

/-!
# Closed hypersurface of class C^{1,1} must have a point of positive Gauss curvature

Source: https://mathoverflow.net/questions/504886
Asked by Gonzalo A. Benavides (2025).

Suppose `S` is a closed (compact, without boundary), connected `d`-dimensional hypersurface
embedded in `ℝ^{d+1}` of class `C^{1,1}`. Because `S` is `C^{1,1}`, its shape operator
(Weingarten map) and Gauss-Kronecker curvature are defined almost everywhere. Must there
exist a point of `S` at which the Gauss curvature is strictly positive?

Formalization notes.
* An embedded `d`-dimensional `C^{1,1}` hypersurface without boundary in `ℝ^{d+1}` (`d ≥ 1`)
  is formalized via local `C^{1,1}` graph charts: around every point `p ∈ S`, there is an
  orthonormal frame `T` and an open neighborhood `U ∋ p` in which `S ∩ U` is the graph
  `y ↦ p + T (snocEuclid d y (u y))` over an open ball `B(0, δ) ⊂ ℝ^d` of a function
  `u : ℝ^d → ℝ` that is differentiable on `B(0, δ)` with Lipschitz Fréchet derivative on
  `B(0, δ)` and `u 0 = 0`.
* At a point `y` of a graph chart where `fderiv ℝ u` is differentiable, the first
  fundamental form in the coordinate basis is `G_{ij} = δ_{ij} + ∂_i u(y) ∂_j u(y)`,
  the second fundamental form with respect to the downward unit normal
  `ν_-(y) = T ((∇u(y), -1) / √(1 + ‖∇u(y)‖²))` is
  `II_{ij} = -∂_i ∂_j u(y) / √(1 + ‖∇u(y)‖²)`, the Weingarten map (shape operator) in the
  coordinate basis is `W = G⁻¹ * II`, and the Gauss-Kronecker curvature is `K = det W`.
* Requiring both `(secondFundamentalForm d u 0).PosDef` (all principal curvatures strictly
  positive with respect to the inward-bending normal) and `0 < gaussCurvature d u 0` gives
  an orientation-unambiguous positive-Gauss-curvature elliptic point for every dimension
  `d ≥ 1` (even or odd).
-/

namespace OMA.S_mo_504886

/-- Embed `(y, t) ∈ ℝ^d × ℝ` into `ℝ^{d+1}` by appending `t` as the last coordinate. -/
noncomputable def snocEuclid (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp y) t)

/-- A local `C^{1,1}` graph chart for `S ⊆ ℝ^{d+1}` centered at `p` in an orthonormal frame `T`:
on an open neighborhood `U` of `p`, `S ∩ U` is the graph of a `C^{1,1}` function `u` over
the open ball `B(0, δ) ⊂ ℝ^d` with `u 0 = 0`. -/
def IsC11GraphChart (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (p : EuclideanSpace ℝ (Fin (d + 1)))
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (U : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOpen U ∧ p ∈ U ∧ 0 < δ ∧
  (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, DifferentiableAt ℝ u y) ∧
  (∃ L : NNReal, LipschitzOnWith L (fderiv ℝ u) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)) ∧
  u 0 = 0 ∧
  S ∩ U = (fun y : EuclideanSpace ℝ (Fin d) => p + T (snocEuclid d y (u y))) ''
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ

/-- `S ⊆ ℝ^{d+1}` is an embedded `d`-dimensional `C^{1,1}` hypersurface without boundary. -/
def IsC11Hypersurface (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) : Prop :=
  ∀ p ∈ S, ∃ (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) (δ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
    IsC11GraphChart d S p T U δ u

/-- The first fundamental form `G_{ij} = δ_{ij} + ∂_i u(y) ∂_j u(y)` of a graph chart at `y`. -/
noncomputable def firstFundamentalForm (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d =>
    (if i = j then (1 : ℝ) else 0) +
      fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)) *
      fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ))

/-- The Hessian matrix `H_{ij} = ∂_i ∂_j u(y)` of `u` at `y`. -/
noncomputable def hessianMatrix (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d =>
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- The second fundamental form `II_{ij} = -∂_i ∂_j u(y) / √(1 + ∑_k (∂_k u(y))²)` of a graph
chart at `y` with respect to the downward unit normal. -/
noncomputable def secondFundamentalForm (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (-(1 / Real.sqrt (1 + ∑ k : Fin d, (fderiv ℝ u y (EuclideanSpace.single k (1 : ℝ))) ^ 2))) •
    hessianMatrix d u y

/-- The shape operator (Weingarten map) `W = G⁻¹ * II` of a graph chart at `y` in the
coordinate basis. -/
noncomputable def shapeOperator (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (firstFundamentalForm d u y)⁻¹ * secondFundamentalForm d u y

/-- The Gauss-Kronecker curvature `K = det(W)` of a graph chart at `y`. -/
noncomputable def gaussCurvature (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (shapeOperator d u y).det

/-- Every closed (compact, without boundary), connected `d`-dimensional `C^{1,1}` hypersurface
embedded in `ℝ^{d+1}` (`d ≥ 1`) has a point at which the shape operator is well-defined,
all principal curvatures (for the inward-bending unit normal) are strictly positive, and the
Gauss curvature is strictly positive. -/
theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (S : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      IsCompact S → IsConnected S → IsC11Hypersurface d S →
      ∃ (q : EuclideanSpace ℝ (Fin (d + 1))), q ∈ S ∧
        ∃ (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
          (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) (δ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsC11GraphChart d S q T U δ u ∧
          DifferentiableAt ℝ (fderiv ℝ u) 0 ∧
          (secondFundamentalForm d u 0).PosDef ∧
          0 < gaussCurvature d u 0 := by
  sorry

end OMA.S_mo_504886
