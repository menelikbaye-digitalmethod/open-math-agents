import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-!
# Dynamical obstruction for a vector field to have a harmonic divergence

MathOverflow 454947: https://mathoverflow.net/questions/454947

Given a real-analytic vector field $X$ on a manifold $M$ (in particular $M = \mathbb{R}^2$),
can one always find a smooth Riemannian metric $g$ and a smooth volume form $\Omega$ on $M$
(either independent of $g$, or compatible $\Omega = \Omega_g$) such that the divergence
$\operatorname{Div}_\Omega X$ is a harmonic function with respect to the Laplace–Beltrami
operator $\Delta_g$?

On $\mathbb{R}^2$, any smooth volume form is $\Omega = \rho\,dx_0 \wedge dx_1$ for a smooth
non-vanishing density $\rho : \mathbb{R}^2 \to \mathbb{R}$, giving
$$\operatorname{Div}_\Omega X = \frac{1}{\rho}\sum_{i=0}^1 \frac{\partial}{\partial x_i}(\rho X_i),$$
and the Laplace–Beltrami operator of a smooth Riemannian metric $g$ is
$$\Delta_g u = \frac{1}{\sqrt{\det g}}\sum_{i,j=0}^1
  \frac{\partial}{\partial x_i}\!\left(\sqrt{\det g}\,g^{ij}\frac{\partial u}{\partial x_j}\right).$$

We state the question on $\mathbb{R}^2$ in the most permissive form, allowing any smooth
Riemannian metric $g$ and any smooth non-vanishing volume density $\rho$ (which subsumes
both the Euclidean metric case and the compatible $\Omega = \Omega_g$ case).
-/

namespace OMA.S_mo_454947

open scoped BigOperators

/-- Coordinate partial derivative $\partial_i f(x)$ on $\mathbb{R}^2$. -/
noncomputable def partialDeriv (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Determinant of a $2 \times 2$ matrix field $g$ at $x$. -/
def metricDet (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  g x 0 0 * g x 1 1 - g x 0 1 * g x 1 0

/-- Inverse $2 \times 2$ matrix field $(g^{ij})$ at $x$. -/
noncomputable def metricInv (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => g x 1 1 / metricDet g x
    | 0, 1 => -g x 0 1 / metricDet g x
    | 1, 0 => -g x 1 0 / metricDet g x
    | 1, 1 => g x 0 0 / metricDet g x

/-- A smooth Riemannian metric on $\mathbb{R}^2$: smooth, symmetric, positive definite at every point. -/
def IsSmoothRiemannianMetric (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x => g x i j)) ∧
  (∀ x : Fin 2 → ℝ, ∀ i j : Fin 2, g x i j = g x j i) ∧
  (∀ x : Fin 2 → ℝ, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 2, ∑ j : Fin 2, g x i j * v i * v j)

/-- Divergence of a vector field $X$ on $\mathbb{R}^2$ with respect to the volume form
$\Omega = \rho\,dx_0 \wedge dx_1$. -/
noncomputable def divVol (ρ : (Fin 2 → ℝ) → ℝ) (X : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) : ℝ :=
  (1 / ρ x) * ∑ i : Fin 2, partialDeriv i (fun y => ρ y * X y i) x

/-- Laplace–Beltrami operator $\Delta_g u$ on $(\mathbb{R}^2, g)$. -/
noncomputable def laplaceBeltrami (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / Real.sqrt (metricDet g x)) *
    ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv i (fun y => Real.sqrt (metricDet g y) * metricInv g y i j * partialDeriv j u y) x

/-- Does every real-analytic vector field on $\mathbb{R}^2$ admit a smooth Riemannian metric $g$
and a smooth volume form $\Omega = \rho\,dx_0 \wedge dx_1$ such that $\operatorname{Div}_\Omega X$
is $g$-harmonic? -/
theorem main :
    ∀ (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ i : Fin 2, AnalyticOnNhd ℝ (fun x => X x i) Set.univ) →
      ∃ (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (ρ : (Fin 2 → ℝ) → ℝ),
        IsSmoothRiemannianMetric g ∧
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        (∀ x : Fin 2 → ℝ, ρ x ≠ 0) ∧
        (∀ x : Fin 2 → ℝ, laplaceBeltrami g (divVol ρ X) x = 0) := by
  sorry

end OMA.S_mo_454947
