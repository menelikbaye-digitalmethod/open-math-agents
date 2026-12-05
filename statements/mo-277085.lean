import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Matrix.Basic

/-!
Problem: mo-277085 — Flat Riemannian metrics adapted to quadratic vector fields with center
Source: https://mathoverflow.net/questions/277085
LeftToSolve: https://lefttosolve.com/p/mo-277085

Assume that `P(x, y), Q(x, y) ∈ ℝ[x, y]` are two polynomials of degree `2` with
`P(0, 0) = Q(0, 0) = 0`. Suppose that the planar vector field
  `x' = P(x, y),  y' = Q(x, y)`
has a center singularity at the origin (the origin is surrounded by a band of closed orbits).
Let `C = {(x, y) ∈ ℝ² | y P(x, y) - x Q(x, y) = 0}`.
Is there a flat (zero Gaussian curvature) Riemannian metric on `ℝ² \ C` such that all
closed orbits of the vector field lying in `ℝ² \ C` are closed geodesics?
-/

namespace OMA.S_mo_277085

/-- A polynomial function `P : ℝ² → ℝ` of total degree `2` vanishing at the origin. -/
def IsDegreeTwoZeroAtOrigin (P : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ a₁ a₂ b₁₁ b₁₂ b₂₂ : ℝ,
    (b₁₁ ≠ 0 ∨ b₁₂ ≠ 0 ∨ b₂₂ ≠ 0) ∧
    ∀ p : Fin 2 → ℝ,
      P p = a₁ * p 0 + a₂ * p 1 + b₁₁ * (p 0) ^ 2 + b₁₂ * (p 0 * p 1) + b₂₂ * (p 1) ^ 2

/-- A closed (non-constant periodic) orbit of the planar system `x' = P(x, y), y' = Q(x, y)`. -/
def IsClosedOrbit (P Q : (Fin 2 → ℝ) → ℝ) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  (∃ T > 0, ∀ t : ℝ, γ (t + T) = γ t) ∧
  (∀ t : ℝ, HasDerivAt γ ![P (γ t), Q (γ t)] t) ∧
  (∀ t : ℝ, ![P (γ t), Q (γ t)] ≠ 0)

/-- The vector field `(P, Q)` has a center singularity at the origin: there is a punctured
neighborhood of `0` in which every point lies on a closed orbit in `ℝ² \ {0}`. -/
def HasCenterAtOrigin (P Q : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ r > 0, ∀ p : Fin 2 → ℝ, p ≠ 0 → ‖p‖ < r →
    ∃ γ : ℝ → Fin 2 → ℝ, IsClosedOrbit P Q γ ∧ γ 0 = p ∧ ∀ t : ℝ, γ t ≠ 0

/-- The complement `ℝ² \ C` of the algebraic curve `C = {(x, y) | y P(x, y) - x Q(x, y) = 0}`. -/
def domainComplement (P Q : (Fin 2 → ℝ) → ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 1 * P p - p 0 * Q p ≠ 0}

/-- A smooth Riemannian metric on an open set `U ⊆ ℝ²`, given in global Cartesian coordinates
by a smooth field `g : ℝ² → M₂(ℝ)` of symmetric positive definite matrices on `U`. -/
def IsSmoothRiemannianMetricOn (U : Set (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) U) ∧
  (∀ x ∈ U, ∀ i j : Fin 2, g x i j = g x j i) ∧
  (∀ x ∈ U, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g x i j * v i * v j)

/-- The `i`-th partial derivative of a scalar function on `ℝ²`. -/
noncomputable def partialDeriv (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- Determinant `g₀₀ g₁₁ - g₀₁ g₁₀` of a `2 × 2` metric tensor at `x`. -/
def metricDet (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  g x 0 0 * g x 1 1 - g x 0 1 * g x 1 0

/-- Inverse metric tensor `g^{ij}(x)` in `2D` coordinates. -/
noncomputable def metricInv (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := metricDet g x
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => g x 1 1 / D
    | 0, 1 => -(g x 0 1) / D
    | 1, 0 => -(g x 1 0) / D
    | 1, 1 => g x 0 0 / D

/-- Christoffel symbols of the first kind:
`Γ_{k, ij}(x) = (1/2) (∂_i g_{kj}(x) + ∂_j g_{ki}(x) - ∂_k g_{ij}(x))`. -/
noncomputable def christoffelLower (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDeriv i (fun y => g y k j) x +
     partialDeriv j (fun y => g y k i) x -
     partialDeriv k (fun y => g y i j) x)

/-- Christoffel symbols of the second kind: `Γ^k_{ij}(x) = ∑_l g^{kl}(x) Γ_{l, ij}(x)`. -/
noncomputable def christoffelUpper (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, metricInv g x k l * christoffelLower g x l i j

/-- Riemann curvature tensor components `R^k_{l i j}(x)` in `2D` coordinates. -/
noncomputable def riemannUpper (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k l i j : Fin 2) : ℝ :=
  partialDeriv i (fun y => christoffelUpper g y k j l) x -
  partialDeriv j (fun y => christoffelUpper g y k i l) x +
  ∑ m : Fin 2,
    (christoffelUpper g x k i m * christoffelUpper g x m j l -
     christoffelUpper g x k j m * christoffelUpper g x m i l)

/-- Gaussian curvature `K_g(x) = R_{0101}(x) / det(g(x))` of a `2D` Riemannian metric `g`. -/
noncomputable def gaussianCurvature (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  (∑ k : Fin 2, g x 0 k * riemannUpper g x k 1 0 1) / metricDet g x

/-- A `C^2` curve `c` is a (parametrized) geodesic of `g` on `I ⊆ ℝ` if `c(I) ⊆ U` and `c`
satisfies the Levi-Civita geodesic equation
`∑_j g_{kj}(c(s)) c''_j(s) + ∑_{i,j} Γ_{k,ij}(c(s)) c'_i(s) c'_j(s) = 0`. -/
def IsGeodesicOn (U : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧
  (∀ s ∈ I, c s ∈ U) ∧
  ∀ s ∈ I, ∀ k : Fin 2,
    (∑ j : Fin 2, g (c s) k j * iteratedDeriv 2 (fun u => c u j) s) +
    (∑ i : Fin 2, ∑ j : Fin 2,
      christoffelLower g (c s) k i j *
        deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0

/--
For every quadratic polynomial vector field `x' = P(x, y), y' = Q(x, y)` of degree `2`
with `P(0, 0) = Q(0, 0) = 0` having a center singularity at the origin, does there exist
a smooth flat (zero Gaussian curvature) Riemannian metric on `ℝ² \ C`
(where `C = {(x, y) | y P(x, y) - x Q(x, y) = 0}`) such that all closed orbits lying in
`ℝ² \ C` are unparametrized geodesics?
-/
theorem main :
    ∀ (P Q : (Fin 2 → ℝ) → ℝ),
      IsDegreeTwoZeroAtOrigin P →
      IsDegreeTwoZeroAtOrigin Q →
      HasCenterAtOrigin P Q →
      ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsSmoothRiemannianMetricOn (domainComplement P Q) g ∧
        (∀ x ∈ domainComplement P Q, gaussianCurvature g x = 0) ∧
        ∀ γ : ℝ → Fin 2 → ℝ,
          IsClosedOrbit P Q γ →
          (∀ t : ℝ, γ t ∈ domainComplement P Q) →
          ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : ℝ → ℝ),
            0 < ε ∧
            ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧
            τ 0 = t₀ ∧
            (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
            IsGeodesicOn (domainComplement P Q) g (γ ∘ τ) (Set.Ioo (-ε) ε) := by
  sorry

end OMA.S_mo_277085
