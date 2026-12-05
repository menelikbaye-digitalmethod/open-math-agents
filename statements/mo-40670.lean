import Mathlib

/-!
# A non-elliptic PDE

Source: https://mathoverflow.net/questions/40670
Credit: @dzako

The question asks whether, on a compact complex surface $X$ and for a given smooth real function
$\sigma : X \to \mathbb{R}$, there exists a smooth real function $\rho : X \to \mathbb{R}$ solving
$$
  \bar{\partial}\partial\rho \wedge \bar{\partial}\partial\rho
  + \bar{\partial}\partial\rho \wedge \bar{\partial}\partial\sigma
  + \bar{\partial}\partial\sigma \wedge \bar{\partial}\partial\sigma = 0.
$$

In any holomorphic coordinate chart $(z_1, z_2) = (x_1 + i y_1, x_2 + i y_2)$ on $X$, writing
$u_{j\bar{k}} = \frac{\partial^2 u}{\partial z_j \partial \bar{z}_k}$, one has
$\bar{\partial}\partial u = -\sum_{j,k=1}^2 u_{j\bar{k}}\, dz_j \wedge d\bar{z}_k$ and
$$
  \bar{\partial}\partial u \wedge \bar{\partial}\partial v
  = \bigl(u_{1\bar{1}} v_{2\bar{2}} + u_{2\bar{2}} v_{1\bar{1}}
          - 2 \operatorname{Re}(u_{1\bar{2}} \overline{v_{1\bar{2}}})\bigr)\,
    dz_1 \wedge d\bar{z}_1 \wedge dz_2 \wedge d\bar{z}_2.
$$
Because $dz_1 \wedge d\bar{z}_1 \wedge dz_2 \wedge d\bar{z}_2$ is nonvanishing on every holomorphic
chart, the PDE holds on $X$ if and only if the scalar coefficient vanishes at every point of every
chart in the holomorphic atlas.
-/

open scoped ContDiff

namespace OMA.S_mo_40670

/-- Standard real basis vectors `(∂/∂x₁, ∂/∂y₁, ∂/∂x₂, ∂/∂y₂)` of `ℂ × ℂ`. -/
def eX1 : ℂ × ℂ := (1, 0)
def eY1 : ℂ × ℂ := (Complex.I, 0)
def eX2 : ℂ × ℂ := (0, 1)
def eY2 : ℂ × ℂ := (0, Complex.I)

/-- Real second directional derivative `∂_b ∂_a v(z)` of a function `v : ℂ × ℂ → ℝ`. -/
noncomputable def dirDeriv2 (v : ℂ × ℂ → ℝ) (a b : ℂ × ℂ) (z : ℂ × ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ v w a) z b

/-- `(1, 1)` entry `∂²v / (∂z₁ ∂z̄₁) = (v_{x₁x₁} + v_{y₁y₁}) / 4` of the complex Hessian. -/
noncomputable def hess11 (v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  (dirDeriv2 v eX1 eX1 z + dirDeriv2 v eY1 eY1 z) / 4

/-- `(2, 2)` entry `∂²v / (∂z₂ ∂z̄₂) = (v_{x₂x₂} + v_{y₂y₂}) / 4` of the complex Hessian. -/
noncomputable def hess22 (v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  (dirDeriv2 v eX2 eX2 z + dirDeriv2 v eY2 eY2 z) / 4

/-- Real part of `∂²v / (∂z₁ ∂z̄₂) = ((v_{x₁x₂} + v_{y₁y₂}) + i (v_{x₁y₂} - v_{y₁x₂})) / 4`. -/
noncomputable def hess12Re (v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  (dirDeriv2 v eX1 eX2 z + dirDeriv2 v eY1 eY2 z) / 4

/-- Imaginary part of `∂²v / (∂z₁ ∂z̄₂)`. -/
noncomputable def hess12Im (v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  (dirDeriv2 v eX1 eY2 z - dirDeriv2 v eY1 eX2 z) / 4

/-- Coefficient of `dz₁ ∧ dz̄₁ ∧ dz₂ ∧ dz̄₂` in `∂̄∂u ∧ ∂̄∂v`. -/
noncomputable def ddbarWedge (u v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  hess11 u z * hess22 v z + hess22 u z * hess11 v z -
    2 * (hess12Re u z * hess12Re v z + hess12Im u z * hess12Im v z)

/-- A real-valued function `u : X → ℝ` on a complex surface `X` is `C^∞` smooth if its expression
in every holomorphic chart is `C^∞` smooth as a real function. -/
def IsSmoothOnSurface {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    (u : X → ℝ) : Prop :=
  ∀ e ∈ atlas (ℂ × ℂ) X, ContDiffOn ℝ (∞ : WithTop ℕ∞) (u ∘ e.symm) e.target

/-- `ρ` solves `∂̄∂ρ ∧ ∂̄∂ρ + ∂̄∂ρ ∧ ∂̄∂σ + ∂̄∂σ ∧ ∂̄∂σ = 0` on the complex surface `X`. -/
def SolvesPDE {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    (ρ σ : X → ℝ) : Prop :=
  ∀ e ∈ atlas (ℂ × ℂ) X, ∀ z ∈ e.target,
    ddbarWedge (ρ ∘ e.symm) (ρ ∘ e.symm) z +
    ddbarWedge (ρ ∘ e.symm) (σ ∘ e.symm) z +
    ddbarWedge (σ ∘ e.symm) (σ ∘ e.symm) z = 0

/-- For every connected compact complex surface `X` and every smooth real function `σ : X → ℝ`,
there exists a smooth real function `ρ : X → ℝ` solving
`∂̄∂ρ ∧ ∂̄∂ρ + ∂̄∂ρ ∧ ∂̄∂σ + ∂̄∂σ ∧ ∂̄∂σ = 0`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (ℂ × ℂ) X] [IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) (∞ : WithTop ℕ∞) X]
      (σ : X → ℝ),
      IsSmoothOnSurface σ →
      ∃ ρ : X → ℝ, IsSmoothOnSurface ρ ∧ SolvesPDE ρ σ := by
  sorry

end OMA.S_mo_40670
