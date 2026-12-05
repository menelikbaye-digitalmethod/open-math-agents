import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Problem: mo-385173 — Are all linear vector fields geodesible vector fields?
Source: https://mathoverflow.net/questions/385173
LeftToSolve: https://lefttosolve.com/p/mo-385173

Assume that `A ∈ M_n(ℝ)` is a nonsingular matrix (`det A ≠ 0`).
Is the flow of the linear vector field `X' = A X` a geodesible flow on `ℝⁿ \ {0}`?
Namely, is there a smooth Riemannian metric `g` on `ℝⁿ \ {0}` such that the trajectories
of `X' = A X` are unparametrized geodesics of `g`?
-/

namespace OMA.S_mo_385173

/-- The punctured Euclidean space `ℝⁿ \ {0}`. -/
def puncturedSpace (n : ℕ) : Set (Fin n → ℝ) := {x | x ≠ 0}

/-- A smooth Riemannian metric on `ℝⁿ \ {0}`, given in standard global coordinates by a
smooth field `g : ℝⁿ → M_n(ℝ)` of symmetric positive definite matrices on `ℝⁿ \ {0}`. -/
def IsSmoothRiemannianMetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) (puncturedSpace n)) ∧
  (∀ x ∈ puncturedSpace n, ∀ i j : Fin n, g x i j = g x j i) ∧
  (∀ x ∈ puncturedSpace n, ∀ v : Fin n → ℝ, v ≠ 0 →
    0 < ∑ i : Fin n, ∑ j : Fin n, g x i j * v i * v j)

/-- The `i`-th partial derivative of a scalar function on `ℝⁿ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- The Christoffel symbols of the first kind:
`Γ_{k, ij}(x) = (1/2) (∂_i g_{kj}(x) + ∂_j g_{ki}(x) - ∂_k g_{ij}(x))`. -/
noncomputable def christoffelLower {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDeriv i (fun y => g y k j) x +
     partialDeriv j (fun y => g y k i) x -
     partialDeriv k (fun y => g y i j) x)

/-- A `C^2` curve `c` is a (parametrized) geodesic of `g` on `I ⊆ ℝ` if `c(I) ⊆ ℝⁿ \ {0}`
and `c` satisfies the Levi-Civita geodesic equation
`∑_j g_{kj}(c(s)) c''_j(s) + ∑_{i,j} Γ_{k,ij}(c(s)) c'_i(s) c'_j(s) = 0`
for every `s ∈ I` and `k : Fin n`. -/
def IsGeodesicOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧
  (∀ s ∈ I, c s ∈ puncturedSpace n) ∧
  ∀ s ∈ I, ∀ k : Fin n,
    (∑ j : Fin n, g (c s) k j * iteratedDeriv 2 (fun u => c u j) s) +
    (∑ i : Fin n, ∑ j : Fin n,
      christoffelLower g (c s) k i j *
        deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0

/-- The linear vector field `X(x) = A x` is geodesible on `ℝⁿ \ {0}` if there exists a smooth
Riemannian metric `g` on `ℝⁿ \ {0}` such that every trajectory `γ : ℝ → ℝⁿ \ {0}` of
`γ'(t) = A γ(t)` is an unparametrized geodesic of `g` (locally reparametrizable as a
geodesic of `g` around every time `t₀`). -/
def IsGeodesibleLinearField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    IsSmoothRiemannianMetric g ∧
    ∀ (γ : ℝ → Fin n → ℝ),
      (∀ t : ℝ, γ t ∈ puncturedSpace n) →
      (∀ t : ℝ, HasDerivAt γ (A.mulVec (γ t)) t) →
      ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧
        ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧
        τ 0 = t₀ ∧
        (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn g (γ ∘ τ) (Set.Ioo (-ε) ε)

/--
For every `n ≥ 1` and every nonsingular matrix `A ∈ M_n(ℝ)`, is the linear vector field
`X' = A X` geodesible on `ℝⁿ \ {0}`?
-/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ),
      A.det ≠ 0 →
      IsGeodesibleLinearField A := by
  sorry

end OMA.S_mo_385173
