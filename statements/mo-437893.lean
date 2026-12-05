import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Strongly constant divergence vector fields

Source: https://mathoverflow.net/questions/437893/strongly-constant-divergence-vector-fields
(Ali Taghavi, 4 January 2023; CC BY-SA 4.0).
Credit: @dzako

Question: Let `M` be a manifold equipped with a volume form `Ω`. A vector field `X` is called a
*strongly constant divergence vector field* (with respect to `Ω`) if for every vector field `Y` in
the centralizer `C(X)` (i.e., `[X, Y] = 0`), we have `Div_Ω(Y) = 0`.
What is an example of a constant divergence vector field `X` on a manifold `(M, Ω)` which is
strongly constant divergence with respect to NO volume form on `M`?

Conventions:
* We take the compact 2-torus `M = ℝ² / (2πℤ)²` (the same manifold used in the source's Kronecker
  example), modeling smooth functions on `M` as `C^∞` `(2π, 2π)`-biperiodic functions `ℝ × ℝ → ℝ`,
  smooth vector fields as pairs `(X₁, X₂)` of such functions, and smooth volume forms `Ω = ρ dx ∧ dy`
  by nowhere-vanishing smooth biperiodic densities `ρ : ℝ × ℝ → ℝ`.
* For a vector field `Y = (Y₁, Y₂)` and volume form `Ω = ρ dx ∧ dy`,
  `Div_Ω(Y) = (∂_x(ρ Y₁) + ∂_y(ρ Y₂)) / ρ`.
* `main` asserts the existence of a constant-divergence vector field `X` on `(T², Ω₀)` that is
  strongly constant divergence with respect to no volume form `Ω` on `T²`.
-/

namespace OMA.S_mo_437893

open scoped ContDiff

/-- A smooth (`C^∞`) `(2π, 2π)`-biperiodic function on `ℝ²`, representing a smooth function on
the 2-torus `T² = ℝ² / (2πℤ)²`. -/
def IsTorusFun (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
  ∀ x y : ℝ, f (x + 2 * Real.pi, y) = f (x, y) ∧ f (x, y + 2 * Real.pi) = f (x, y)

/-- A smooth vector field `X = X₁ ∂_x + X₂ ∂_y` on the 2-torus `T²`. -/
def IsTorusVF (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop :=
  IsTorusFun X.1 ∧ IsTorusFun X.2

/-- A smooth volume form `Ω = ρ dx ∧ dy` on `T²`, represented by its nowhere-vanishing smooth
biperiodic density `ρ`. -/
def IsVolumeDensity (ρ : ℝ × ℝ → ℝ) : Prop :=
  IsTorusFun ρ ∧ ∀ p : ℝ × ℝ, ρ p ≠ 0

/-- Partial derivative in the first coordinate `x`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => f (s, p.2)) p.1

/-- Partial derivative in the second coordinate `y`. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (p.1, t)) p.2

/-- Two vector fields `X, Y` on `T²` commute (`Y ∈ C(X)` iff `[X, Y] = 0`). -/
def Commutes (X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop :=
  ∀ p : ℝ × ℝ,
    X.1 p * dx Y.1 p + X.2 p * dy Y.1 p - (Y.1 p * dx X.1 p + Y.2 p * dy X.1 p) = 0 ∧
    X.1 p * dx Y.2 p + X.2 p * dy Y.2 p - (Y.1 p * dx X.2 p + Y.2 p * dy X.2 p) = 0

/-- The divergence `Div_Ω(Y)` of a vector field `Y` on `T²` with respect to the volume form
`Ω = ρ dx ∧ dy`. -/
noncomputable def divWrt (ρ : ℝ × ℝ → ℝ) (Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ :=
  (dx (fun q => ρ q * Y.1 q) p + dy (fun q => ρ q * Y.2 q) p) / ρ p

/-- On the 2-torus `T²`, there exists a volume form `Ω₀` and a vector field `X` of constant
divergence with respect to `Ω₀` which is strongly constant divergence with respect to no volume
form on `T²`. -/
theorem main :
    ∃ (ρ₀ : ℝ × ℝ → ℝ) (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      IsVolumeDensity ρ₀ ∧
      IsTorusVF X ∧
      (∃ c : ℝ, ∀ p : ℝ × ℝ, divWrt ρ₀ X p = c) ∧
      (∀ ρ : ℝ × ℝ → ℝ, IsVolumeDensity ρ →
        ∃ Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ),
          IsTorusVF Y ∧ Commutes X Y ∧ ¬ (∀ p : ℝ × ℝ, divWrt ρ Y p = 0)) := by
  sorry

end OMA.S_mo_437893
