import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Matrix.Basic

/-!
# Non-geodesible planar vector field with orthogonal Jacobian columns

MathOverflow 395207: https://mathoverflow.net/questions/395207
LeftToSolve: https://lefttosolve.com/p/mo-395207

Is there a smooth vector field $X = P\partial_x + Q\partial_y$ on $\mathbb{R}^2$ satisfying
$$P_x P_y + Q_x Q_y = 0$$
everywhere on $\mathbb{R}^2$ such that $X$ is not geodesible on $\mathbb{R}^2 \setminus S$, where
$S = \{p \in \mathbb{R}^2 \mid X(p) = 0\}$ is the singular set of $X$?

A non-vanishing vector field $X$ on an open set $\Omega \subseteq \mathbb{R}^2$ is *geodesible* if
there exists a smooth Riemannian metric $g$ on $\Omega$ such that every integral curve of $X$ in
$\Omega$ is an unparametrized geodesic with respect to $g$.
-/

namespace OMA.S_mo_395207

open scoped BigOperators

/-- A smooth Riemannian metric on an open set $\Omega \subseteq \mathbb{R}^2$, given in standard
global coordinates by a smooth field `g : ℝ² → M₂(ℝ)` of symmetric positive definite matrices
on $\Omega$. -/
def IsSmoothRiemannianMetricOn (Ω : Set (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) Ω) ∧
  (∀ x ∈ Ω, ∀ i j : Fin 2, g x i j = g x j i) ∧
  (∀ x ∈ Ω, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g x i j * v i * v j)

/-- The `i`-th partial derivative of a scalar function on $\mathbb{R}^2$. -/
noncomputable def partialDeriv (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- Christoffel symbols of the first kind:
$\Gamma_{k, ij}(x) = \frac{1}{2}(\partial_i g_{kj}(x) + \partial_j g_{ki}(x) - \partial_k g_{ij}(x))$. -/
noncomputable def christoffelLower
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDeriv i (fun y => g y k j) x +
     partialDeriv j (fun y => g y k i) x -
     partialDeriv k (fun y => g y i j) x)

/-- A $C^2$ curve $c : I \to \Omega$ is a (parametrized) geodesic of $g$ on $I \subseteq \mathbb{R}$
if it satisfies the Levi-Civita geodesic equation
$\sum_j g_{kj}(c(s)) c''_j(s) + \sum_{i,j} \Gamma_{k,ij}(c(s)) c'_i(s) c'_j(s) = 0$
for all $s \in I$ and $k \in \operatorname{Fin} 2$. -/
def IsGeodesicOn (Ω : Set (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ → Fin 2 → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧
  (∀ s ∈ I, c s ∈ Ω) ∧
  ∀ s ∈ I, ∀ k : Fin 2,
    (∑ j : Fin 2, g (c s) k j * iteratedDeriv 2 (fun u => c u j) s) +
    (∑ i : Fin 2, ∑ j : Fin 2,
      christoffelLower g (c s) k i j *
        deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0

/-- A vector field $X$ on $\Omega \subseteq \mathbb{R}^2$ is *geodesible* if there exists a smooth
Riemannian metric $g$ on $\Omega$ such that every integral curve $\gamma : (a, b) \to \Omega$ of
$X$ is locally reparametrizable as a geodesic of $g$ around every time $t_0 \in (a, b)$. -/
def IsGeodesibleOn (Ω : Set (Fin 2 → ℝ))
    (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
    IsSmoothRiemannianMetricOn Ω g ∧
    ∀ (γ : ℝ → Fin 2 → ℝ) (a b : ℝ),
      a < b →
      (∀ t ∈ Set.Ioo a b, γ t ∈ Ω) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt γ (X (γ t)) t) →
      ∀ t₀ ∈ Set.Ioo a b, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧
        ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧
        τ 0 = t₀ ∧
        (∀ s ∈ Set.Ioo (-ε) ε, τ s ∈ Set.Ioo a b) ∧
        (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn Ω g (γ ∘ τ) (Set.Ioo (-ε) ε)

/-- There exists a smooth vector field $X = P\partial_x + Q\partial_y$ on $\mathbb{R}^2$ satisfying
$P_x P_y + Q_x Q_y = 0$ everywhere on $\mathbb{R}^2$ that is not geodesible on
$\mathbb{R}^2 \setminus S$, where $S = \{p \in \mathbb{R}^2 \mid X(p) = 0\}$. -/
theorem main :
    ∃ X : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X ∧
      (∀ p : Fin 2 → ℝ,
        partialDeriv 0 (fun q => X q 0) p * partialDeriv 1 (fun q => X q 0) p +
        partialDeriv 0 (fun q => X q 1) p * partialDeriv 1 (fun q => X q 1) p = 0) ∧
      ¬ IsGeodesibleOn {p : Fin 2 → ℝ | X p ≠ 0} X := by
  sorry

end OMA.S_mo_395207
