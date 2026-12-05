import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Non-existence of a parametrically compatible metric to a complete geodesible vector field on `ℝ² \ {p, q}`

Source: https://mathoverflow.net/questions/336461/non-existence-of-a-parametrically-compatible-metric-to-a-complete-geodesible-vec
(Ali Taghavi, 18 July 2019; CC BY-SA 4.0).
Credit: @dzako

Question: Is there a complete vector field `X` on `M = ℝ² \ {p, q}` whose foliation is a
geodesible foliation, but there is no Riemannian metric `g` on `M` such that all trajectories of
`X` are length-parametrized geodesics (`|X|_g = 1`)?

Conventions:
* `M = puncturedPlane p q = {x : ℝ × ℝ | x ≠ p ∧ x ≠ q}` is the open twice-punctured plane
  `ℝ² \ {p, q}` for two distinct points `p ≠ q ∈ ℝ × ℝ`.
* A smooth Riemannian metric `g = (g11, g12, g22)` on `M` consists of three `C^∞` functions on `M`
  whose bilinear form `gEval g x u v = g11 x * u.1 * v.1 + g12 x * (u.1 * v.2 + u.2 * v.1) + g22 x * u.2 * v.2`
  is positive-definite at every `x ∈ M`.
* Partial derivatives on `ℝ × ℝ` are `dx f x = deriv (fun s => f (s, x.2)) x.1` and
  `dy f x = deriv (fun t => f (x.1, t)) x.2`.
* A smooth vector field `Y` on `M` has all trajectories as unit-speed geodesics of `g`
  (`IsUnitSpeedGeodesicVF M g Y`) iff `gEval g x (Y x) (Y x) = 1` and the geodesic Euler–Lagrange
  equations `(d/dt)(∂L/∂v_i) = ∂L/∂x_i` (equivalently `∇^g_Y Y = 0`) hold at every `x ∈ M`.
* A complete nowhere-vanishing smooth vector field `X` on `M` has a *geodesible foliation* iff
  there exist a smooth Riemannian metric `g₀` on `M` and a smooth positive rescaling `λ > 0` on
  `M` such that `λ • X` (which spans the exact same 1D foliation) satisfies
  `IsUnitSpeedGeodesicVF M g₀ (fun x => λ x • X x)`.
* `main` asserts the affirmative answer for every pair of distinct punctures `p ≠ q` in `ℝ²`.
-/

namespace OMA.S_mo_336461

open scoped ContDiff

/-- The twice-punctured plane `ℝ² \ {p, q}`. -/
def puncturedPlane (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x ≠ p ∧ x ≠ q}

/-- Partial derivative `∂_x f(x₁, x₂)` in the first coordinate. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => f (s, x.2)) x.1

/-- Partial derivative `∂_y f(x₁, x₂)` in the second coordinate. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (x.1, t)) x.2

/-- A symmetric 2-tensor field `g = (g11, g12, g22)` on `ℝ²`. -/
structure MetricField where
  g11 : ℝ × ℝ → ℝ
  g12 : ℝ × ℝ → ℝ
  g22 : ℝ × ℝ → ℝ

/-- Evaluation `g_x(u, v)` of a symmetric 2-tensor field at `x ∈ ℝ²`. -/
def gEval (g : MetricField) (x u v : ℝ × ℝ) : ℝ :=
  g.g11 x * u.1 * v.1 + g.g12 x * (u.1 * v.2 + u.2 * v.1) + g.g22 x * u.2 * v.2

/-- `g` is a smooth (`C^∞`) Riemannian metric on an open subset `M ⊆ ℝ²`. -/
def IsRiemannianMetricOn (M : Set (ℝ × ℝ)) (g : MetricField) : Prop :=
  ContDiffOn ℝ ∞ g.g11 M ∧
  ContDiffOn ℝ ∞ g.g12 M ∧
  ContDiffOn ℝ ∞ g.g22 M ∧
  ∀ x ∈ M, ∀ v : ℝ × ℝ, v ≠ 0 → 0 < gEval g x v v

/-- `X` is a complete, nowhere-vanishing smooth vector field on `M ⊆ ℝ²`. -/
def IsCompleteVFOn (M : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ X M ∧
  (∀ x ∈ M, X x ≠ 0) ∧
  ∀ x₀ ∈ M, ∃ γ : ℝ → ℝ × ℝ,
    γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧ ∀ t : ℝ, HasDerivAt γ (X (γ t)) t

/-- All trajectories of `Y` are unit-speed geodesics of `g` on `M` (`|Y|_g = 1` and `∇^g_Y Y = 0`,
expressed in coordinates via the Euler–Lagrange equations for `L(x, v) = ½ g_x(v, v)`). -/
def IsUnitSpeedGeodesicVF (M : Set (ℝ × ℝ)) (g : MetricField) (Y : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ x ∈ M,
    gEval g x (Y x) (Y x) = 1 ∧
    (let ω₁ : ℝ × ℝ → ℝ := fun z => g.g11 z * (Y z).1 + g.g12 z * (Y z).2
     let ω₂ : ℝ × ℝ → ℝ := fun z => g.g12 z * (Y z).1 + g.g22 z * (Y z).2
     (Y x).1 * dx ω₁ x + (Y x).2 * dy ω₁ x =
       (1 / 2 : ℝ) * (dx g.g11 x * (Y x).1 ^ 2 + 2 * dx g.g12 x * (Y x).1 * (Y x).2 +
         dx g.g22 x * (Y x).2 ^ 2) ∧
     (Y x).1 * dx ω₂ x + (Y x).2 * dy ω₂ x =
       (1 / 2 : ℝ) * (dy g.g11 x * (Y x).1 ^ 2 + 2 * dy g.g12 x * (Y x).1 * (Y x).2 +
         dy g.g22 x * (Y x).2 ^ 2))

/-- Affirmative answer to MathOverflow 336461: on `M = ℝ² \ {p, q}` (`p ≠ q`), there exists a
complete smooth nowhere-vanishing vector field `X` whose foliation is geodesible (admits a smooth
Riemannian metric `g₀` and positive rescaling `λ > 0` making `λ • X` unit-speed geodesic), yet no
smooth Riemannian metric `g` on `M` makes all trajectories of `X` unit-speed geodesics. -/
theorem main :
    ∀ (p q : ℝ × ℝ), p ≠ q →
      let M := puncturedPlane p q
      ∃ X : ℝ × ℝ → ℝ × ℝ,
        IsCompleteVFOn M X ∧
        (∃ (g₀ : MetricField) (lam : ℝ × ℝ → ℝ),
          IsRiemannianMetricOn M g₀ ∧
          ContDiffOn ℝ ∞ lam M ∧
          (∀ x ∈ M, 0 < lam x) ∧
          IsUnitSpeedGeodesicVF M g₀ (fun x => (lam x * (X x).1, lam x * (X x).2))) ∧
        ¬ ∃ g : MetricField, IsRiemannianMetricOn M g ∧ IsUnitSpeedGeodesicVF M g X := by
  sorry

end OMA.S_mo_336461
