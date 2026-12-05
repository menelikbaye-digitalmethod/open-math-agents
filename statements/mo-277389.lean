import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Geodesibility of non-vanishing holomorphic vector fields

MathOverflow 277389: https://mathoverflow.net/questions/277389
LeftToSolve: https://lefttosolve.com/p/mo-277389

A non-vanishing vector field $V$ on a smooth manifold $M$ is called *geodesible* if there exists
a smooth Riemannian metric $g$ on $M$ such that all trajectories of $V$ are (unparametrized)
geodesics with respect to $g$.

Given an open subset $U \subseteq \mathbb{C}^n$ ($n \ge 1$) and a non-vanishing holomorphic map
$V : U \to \mathbb{C}^n$, identifying $\mathbb{C}^n$ with $\mathbb{R}^{2n}$ turns $V$ into a
smooth non-vanishing vector field on $U \subseteq \mathbb{R}^{2n}$. Is every such holomorphic
vector field necessarily geodesible?
-/

namespace OMA.S_mo_277389

open scoped BigOperators

/-- Canonical identification $\mathbb{R}^{2n} \to \mathbb{C}^n$ sending
$(x_0, x_1, \dots, x_{2n-2}, x_{2n-1})$ to $(x_0 + i x_1, \dots, x_{2n-2} + i x_{2n-1})$. -/
def realToComplex {n : ℕ} (x : Fin (2 * n) → ℝ) : Fin n → ℂ :=
  fun k => ⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩

/-- Canonical identification $\mathbb{C}^n \to \mathbb{R}^{2n}$ sending
$(z_0, \dots, z_{n-1})$ to $(\operatorname{Re} z_0, \operatorname{Im} z_0, \dots,
\operatorname{Re} z_{n-1}, \operatorname{Im} z_{n-1})$. -/
def complexToReal {n : ℕ} (z : Fin n → ℂ) : Fin (2 * n) → ℝ :=
  fun i => if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).re else (z ⟨i.1 / 2, by omega⟩).im

/-- The real vector field on $\mathbb{R}^{2n}$ induced by a map $V : \mathbb{C}^n \to \mathbb{C}^n$. -/
def realVectorField {n : ℕ} (V : (Fin n → ℂ) → (Fin n → ℂ))
    (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
  complexToReal (V (realToComplex x))

/-- A smooth Riemannian metric on an open set $\Omega \subseteq \mathbb{R}^m$, given in standard
global coordinates by a smooth field `g : ℝ^m → M_m(ℝ)` of symmetric positive definite matrices
on $\Omega$. -/
def IsSmoothRiemannianMetricOn {m : ℕ} (Ω : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) Ω) ∧
  (∀ x ∈ Ω, ∀ i j : Fin m, g x i j = g x j i) ∧
  (∀ x ∈ Ω, ∀ v : Fin m → ℝ, v ≠ 0 →
    0 < ∑ i : Fin m, ∑ j : Fin m, g x i j * v i * v j)

/-- The `i`-th partial derivative of a scalar function on $\mathbb{R}^m$. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- Christoffel symbols of the first kind:
$\Gamma_{k, ij}(x) = \frac{1}{2}(\partial_i g_{kj}(x) + \partial_j g_{ki}(x) - \partial_k g_{ij}(x))$. -/
noncomputable def christoffelLower {m : ℕ}
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (k i j : Fin m) : ℝ :=
  (1 / 2 : ℝ) *
    (partialDeriv i (fun y => g y k j) x +
     partialDeriv j (fun y => g y k i) x -
     partialDeriv k (fun y => g y i j) x)

/-- A $C^2$ curve $c : I \to \Omega$ is a (parametrized) geodesic of $g$ on $I \subseteq \mathbb{R}$
if it satisfies the Levi-Civita geodesic equation
$\sum_j g_{kj}(c(s)) c''_j(s) + \sum_{i,j} \Gamma_{k,ij}(c(s)) c'_i(s) c'_j(s) = 0$
for all $s \in I$ and $k \in \operatorname{Fin} m$. -/
def IsGeodesicOn {m : ℕ} (Ω : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ → Fin m → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 c I ∧
  (∀ s ∈ I, c s ∈ Ω) ∧
  ∀ s ∈ I, ∀ k : Fin m,
    (∑ j : Fin m, g (c s) k j * iteratedDeriv 2 (fun u => c u j) s) +
    (∑ i : Fin m, ∑ j : Fin m,
      christoffelLower g (c s) k i j *
        deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0

/-- A vector field $X$ on $\Omega \subseteq \mathbb{R}^m$ is *geodesible* if there exists a smooth
Riemannian metric $g$ on $\Omega$ such that every integral curve $\gamma : (a, b) \to \Omega$ of
$X$ is locally reparametrizable as a geodesic of $g$ around every time $t_0 \in (a, b)$. -/
def IsGeodesibleOn {m : ℕ} (Ω : Set (Fin m → ℝ))
    (X : (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∃ g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ,
    IsSmoothRiemannianMetricOn Ω g ∧
    ∀ (γ : ℝ → Fin m → ℝ) (a b : ℝ),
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

/--
For every $n \ge 1$, every open set $U \subseteq \mathbb{C}^n$, and every non-vanishing
holomorphic map $V : U \to \mathbb{C}^n$, is the induced real vector field on
$U \subseteq \mathbb{R}^{2n}$ necessarily geodesible?
-/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (U : Set (Fin n → ℂ)), IsOpen U →
    ∀ (V : (Fin n → ℂ) → (Fin n → ℂ)),
      DifferentiableOn ℂ V U →
      (∀ z ∈ U, V z ≠ 0) →
      IsGeodesibleOn (realToComplex ⁻¹' U) (realVectorField V) := by
  sorry

end OMA.S_mo_277389
