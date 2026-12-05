import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Concentration phenomena to a chemotaxis system with indirect signal production

Source: https://arxiv.org/abs/2502.13411
Credit: @MatthewTomas

Formalization of the open problem in Yuri Soga, Concentration phenomena to a chemotaxis system
with indirect signal production (arXiv:2502.13411v2, Section 1): whether mass quantization
(`m = 8 * π`) fails (`m > 8 * π`) for radially symmetric infinite-time blow-up (grow-up)
solutions of the two-dimensional parabolic-ODE-parabolic chemotaxis system (P) with indirect
signal production on a disk `Ω = B_R ⊂ ℝ²` under homogeneous Neumann boundary conditions.

Specifically, Theorem 1.3 proves that every radially symmetric grow-up solution `(u, v, w)`
of (P) with initial data satisfying (1.1) admits a sequence `t_k → ∞`, a weight `m ≥ 8 * π`,
and a nonnegative function `f ∈ L¹(Ω) ∩ C(closure Ω \ {0})` such that
`u(·, t_k) ⇀* m δ(0) + f` in `M(closure Ω)`. In Section 1 (equations (P) and (1.1),
Definition 1.1, Theorem 1.3, Theorem 1.4, and Proposition 2.1), the paper states the
conjecture of `m > 8 * π` for system (P) under suitable radially symmetric initial conditions,
while proving `m > 8 * π` conditionally under uniform boundedness from below of the Lyapunov
functional `F` (Theorem 1.4). We state this conjectured existence of a radially symmetric
grow-up solution with concentration weight `m > 8 * π`; its negation asserts mass quantization
(`m = 8 * π`) for all radially symmetric grow-up solutions of (P) on two-dimensional disks.
-/

namespace OMA.S_arxiv_2502_13411

open Filter MeasureTheory Topology
open scoped BigOperators ContDiff

noncomputable section

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Open disk `B_R = {x ∈ ℝ² : ‖x‖ < R}`. -/
def disk (R : ℝ) : Set R2 :=
  Metric.ball (0 : R2) R

/-- Closed disk `closure B_R = {x ∈ ℝ² : ‖x‖ ≤ R}`. -/
def closedDisk (R : ℝ) : Set R2 :=
  Metric.closedBall (0 : R2) R

/-- Boundary circle `∂B_R = {x ∈ ℝ² : ‖x‖ = R}`. -/
def boundaryCircle (R : ℝ) : Set R2 :=
  Metric.sphere (0 : R2) R

/-- Standard orthonormal basis vector `e_i` of `ℝ²`. -/
def basisVec (i : Fin 2) : R2 :=
  EuclideanSpace.single i 1

/-- Partial derivative `∂_i g(x)` at an interior point `x ∈ ℝ²`. -/
def partialDeriv (i : Fin 2) (g : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ g x (basisVec i)

/-- Spatial Laplacian `Δg(x) = ∂_0² g(x) + ∂_1² g(x)` at an interior point `x ∈ ℝ²`. -/
def laplacian (g : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i : Fin 2, partialDeriv i (partialDeriv i g) x

/-- Chemotactic divergence term `∇ · (u ∇w) = ∑_i ∂_i (u ∂_i w)` at an interior point `x ∈ ℝ²`. -/
def chemotaxisDiv (u w : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i : Fin 2, partialDeriv i (fun y => u y * partialDeriv i w y) x

/-- Outward unit normal derivative `∂g/∂ν(x)` on `∂B_R`, where `ν(x) = R⁻¹ • x`. -/
def outwardNormalDeriv (R : ℝ) (g : R2 → ℝ) (x : R2) : ℝ :=
  fderivWithin ℝ g (closedDisk R) x (R⁻¹ • x)

/-- Radial symmetry on the closed disk `closure B_R`. -/
def IsRadial (R : ℝ) (g : R2 → ℝ) : Prop :=
  ∀ x ∈ closedDisk R, ∀ y ∈ closedDisk R, ‖x‖ = ‖y‖ → g x = g y

/-- Initial data condition (1.1) with radial symmetry on `Ω = B_R`:
`u₀ ∈ C(closure Ω)`, `u₀ ≥ 0`, `u₀ ≢ 0` in `Ω`;
`v₀ ∈ C¹(closure Ω)`, `v₀ ≥ 0` in `Ω`;
`w₀ ∈ C²(closure Ω)`, `w₀ ≥ 0` in `Ω`. -/
def IsValidRadialInitialData (R : ℝ) (u₀ v₀ w₀ : R2 → ℝ) : Prop :=
  IsRadial R u₀ ∧ IsRadial R v₀ ∧ IsRadial R w₀ ∧
  ContinuousOn u₀ (closedDisk R) ∧
  (∀ x ∈ disk R, 0 ≤ u₀ x) ∧
  (∃ x ∈ disk R, u₀ x ≠ 0) ∧
  ContDiffOn ℝ 1 v₀ (closedDisk R) ∧
  (∀ x ∈ disk R, 0 ≤ v₀ x) ∧
  ContDiffOn ℝ 2 w₀ (closedDisk R) ∧
  (∀ x ∈ disk R, 0 ≤ w₀ x)

/-- Parabolic regularity `g ∈ C^{2,1}(closure B_R × (0, ∞))`. -/
def IsC21 (R : ℝ) (g : R2 → ℝ → ℝ) : Prop :=
  let Ωbar := closedDisk R
  let Ipos := Set.Ioi (0 : ℝ)
  ContinuousOn (fun p : R2 × ℝ => g p.1 p.2) (Ωbar ×ˢ Ipos) ∧
  (∀ t ∈ Ipos, ContDiffOn ℝ 2 (fun x => g x t) Ωbar) ∧
  ContinuousOn (fun p : R2 × ℝ => fderivWithin ℝ (fun y => g y p.2) Ωbar p.1) (Ωbar ×ˢ Ipos) ∧
  ContinuousOn
    (fun p : R2 × ℝ =>
      fderivWithin ℝ (fun y => fderivWithin ℝ (fun z => g z p.2) Ωbar y) Ωbar p.1)
    (Ωbar ×ˢ Ipos) ∧
  (∀ x ∈ Ωbar, ContDiffOn ℝ 1 (fun t => g x t) Ipos) ∧
  ContinuousOn (fun p : R2 × ℝ => deriv (fun s => g p.1 s) p.2) (Ωbar ×ˢ Ipos)

/-- Parabolic regularity `g ∈ C^{1,1}(closure B_R × (0, ∞))`. -/
def IsC11 (R : ℝ) (g : R2 → ℝ → ℝ) : Prop :=
  let Ωbar := closedDisk R
  let Ipos := Set.Ioi (0 : ℝ)
  ContinuousOn (fun p : R2 × ℝ => g p.1 p.2) (Ωbar ×ˢ Ipos) ∧
  (∀ t ∈ Ipos, ContDiffOn ℝ 1 (fun x => g x t) Ωbar) ∧
  ContinuousOn (fun p : R2 × ℝ => fderivWithin ℝ (fun y => g y p.2) Ωbar p.1) (Ωbar ×ˢ Ipos) ∧
  (∀ x ∈ Ωbar, ContDiffOn ℝ 1 (fun t => g x t) Ipos) ∧
  ContinuousOn (fun p : R2 × ℝ => deriv (fun s => g p.1 s) p.2) (Ωbar ×ˢ Ipos)

/-- Positive radially symmetric global classical solution `(u, v, w)` to system (P)
on `Ω = B_R` with initial data `(u₀, v₀, w₀)` in the regularity class of Proposition 2.1. -/
def IsRadialClassicalSolution (R : ℝ) (u₀ v₀ w₀ : R2 → ℝ) (u v w : R2 → ℝ → ℝ) : Prop :=
  let Ω := disk R
  let Ωbar := closedDisk R
  let Ipos := Set.Ioi (0 : ℝ)
  let Inonneg := Set.Ici (0 : ℝ)
  IsC21 R u ∧
  ContinuousOn (fun p : R2 × ℝ => u p.1 p.2) (Ωbar ×ˢ Inonneg) ∧
  IsC11 R v ∧
  ContinuousOn (fun p : R2 × ℝ => v p.1 p.2) (Ωbar ×ˢ Inonneg) ∧
  (∀ x ∈ Ωbar, ContDiffOn ℝ 1 (fun t => v x t) Inonneg) ∧
  ContinuousOn (fun p : R2 × ℝ => derivWithin (fun s => v p.1 s) Inonneg p.2) (Ωbar ×ˢ Inonneg) ∧
  IsC21 R w ∧
  ContinuousOn (fun p : R2 × ℝ => w p.1 p.2) (Ωbar ×ˢ Inonneg) ∧
  (∀ t ∈ Inonneg, ContDiffOn ℝ 1 (fun x => w x t) Ωbar) ∧
  ContinuousOn (fun p : R2 × ℝ => fderivWithin ℝ (fun y => w y p.2) Ωbar p.1) (Ωbar ×ˢ Inonneg) ∧
  (∀ t ∈ Inonneg, IsRadial R (fun x => u x t) ∧ IsRadial R (fun x => v x t) ∧
    IsRadial R (fun x => w x t)) ∧
  (∀ x ∈ Ωbar, ∀ t ∈ Ipos, 0 < u x t ∧ 0 < v x t ∧ 0 < w x t) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ipos,
    deriv (fun s => u x s) t = laplacian (fun y => u y t) x -
      chemotaxisDiv (fun y => u y t) (fun y => w y t) x ∧
    deriv (fun s => v x s) t = -v x t + u x t ∧
    deriv (fun s => w x s) t = laplacian (fun y => w y t) x - w x t + v x t) ∧
  (∀ x ∈ boundaryCircle R, ∀ t ∈ Ipos,
    outwardNormalDeriv R (fun y => u y t) x = 0 ∧
    outwardNormalDeriv R (fun y => w y t) x = 0) ∧
  (∀ x ∈ Ω, u x 0 = u₀ x ∧ v x 0 = v₀ x ∧ w x 0 = w₀ x)

/-- Definition 1.1(i): `(u, v, w)` is a grow-up solution if `limsup_{t → ∞} ‖u(·, t)‖_{L^∞(Ω)} = ∞`.
For continuous nonnegative `u(·, t)` on `closure Ω`, this is equivalent to `u` being unbounded
on `Ω × (T, ∞)` for every `T ∈ ℝ`. -/
def IsGrowUp (R : ℝ) (u : R2 → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∀ T : ℝ, ∃ t : ℝ, T < t ∧ ∃ x ∈ disk R, M < u x t

/-- Weak-star convergence `u(·, t_k) ⇀* m δ(0) + f` in `M(closure Ω)` as `k → ∞`
(Theorem 1.3): for every `ξ ∈ C(closure Ω)`,
`∫_Ω u(x, t_k) ξ(x) dx → m ξ(0) + ∫_Ω f(x) ξ(x) dx`. -/
def WeakStarConcentratesAtOrigin (R : ℝ) (u : R2 → ℝ → ℝ) (t : ℕ → ℝ) (m : ℝ)
    (f : R2 → ℝ) : Prop :=
  ∀ ξ : R2 → ℝ, ContinuousOn ξ (closedDisk R) →
    Tendsto (fun k => ∫ x in disk R, u x (t k) * ξ x)
      atTop (𝓝 (m * ξ 0 + ∫ x in disk R, f x * ξ x))

/-- Conjecture of `m > 8 * π` for the parabolic-ODE-parabolic chemotaxis system (P) with
indirect signal production (arXiv:2502.13411v2, Section 1 and Theorem 1.3):
there exist a radius `R > 0`, radially symmetric initial data `(u₀, v₀, w₀)` satisfying (1.1),
a radially symmetric positive classical grow-up solution `(u, v, w)` of (P), a sequence
`t_k → ∞` in `(0, ∞)`, a concentration weight `m > 8 * π`, and a nonnegative function
`f ∈ L¹(Ω) ∩ C(closure Ω \ {0})` such that `u(·, t_k) ⇀* m δ(0) + f` in `M(closure Ω)`.
Its negation is mass quantization (`m = 8 * π`) for all radially symmetric grow-up solutions
of (P) on two-dimensional disks. -/
theorem main :
    ∃ (R : ℝ), 0 < R ∧
    ∃ (u₀ v₀ w₀ : R2 → ℝ) (u v w : R2 → ℝ → ℝ),
      IsValidRadialInitialData R u₀ v₀ w₀ ∧
      IsRadialClassicalSolution R u₀ v₀ w₀ u v w ∧
      IsGrowUp R u ∧
      ∃ (t : ℕ → ℝ) (m : ℝ) (f : R2 → ℝ),
        (∀ k, 0 < t k) ∧
        Tendsto t atTop atTop ∧
        8 * Real.pi < m ∧
        IntegrableOn f (disk R) volume ∧
        ContinuousOn f (closedDisk R \ {0}) ∧
        (∀ x ∈ disk R, 0 ≤ f x) ∧
        WeakStarConcentratesAtOrigin R u t m f := by
  sorry

end

end OMA.S_arxiv_2502_13411
