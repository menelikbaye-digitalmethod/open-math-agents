import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.MetricSpace.Basic

/-!
# Boundary decay of second derivatives of harmonic functions on the unit ball

MathOverflow 495413: https://mathoverflow.net/questions/495413
LeftToSolve: https://lefttosolve.com/p/mo-495413

Let $B_1 \subset \mathbb{R}^n$ ($n \ge 2$) be the open unit ball, and let $h$ be harmonic in $B_1$
and continuous on $\overline{B_1}$ with Dirichlet boundary data $\phi \in C^1(\partial B_1)$.
For $\xi_0 \in \partial B_1$ and any second-order partial derivative $D^2 h = \partial_i \partial_j h$,
it is known that if $\phi \in C^{1,\alpha}(\partial B_1)$ ($\alpha > 0$) then
$$\lim_{r \to 1^-} (1 - r^2) D^2 h(r \xi_0) = 0.$$
Does there exist $n \ge 2$, Dirichlet boundary data $\phi \in C^1(\partial B_1)$, a harmonic
function $h$ in $B_1$ extending $\phi$, a boundary point $\xi_0 \in \partial B_1$, and a
second-order partial derivative $\partial_i \partial_j h$ such that
$\lim_{r \to 1^-} (1 - r^2) \partial_i \partial_j h(r \xi_0)$ fails to exist?
-/

namespace OMA.S_mo_495413

open Filter Topology
open scoped BigOperators

/-- The `i`-th partial derivative of a real-valued function on `ℝⁿ = EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- A function `h : ℝⁿ → ℝ` is harmonic on the open unit ball `B_1 = Metric.ball 0 1` if it is
`C²` on `B_1` and its Laplacian vanishes identically on `B_1`. -/
def IsHarmonicOnUnitBall {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 h (Metric.ball 0 1) ∧
  ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∑ i : Fin n, partialDeriv i (partialDeriv i h) x = 0

/-- A function `φ` is `C¹` on the unit sphere `∂B_1` if it is `C¹` on an open neighborhood of
`Metric.sphere 0 1` in `ℝⁿ` (equivalently, any `C¹` function on `S^{n-1}` admits a `C¹`
degree-0 radial extension to `ℝⁿ \ {0}`). -/
def IsC1OnUnitSphere {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen U ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U ∧ ContDiffOn ℝ 1 φ U

/--
Does there exist $n \ge 2$, a harmonic function $h$ on the unit ball $B_1 \subset \mathbb{R}^n$
continuous on $\overline{B_1}$ with $C^1$ boundary data $\phi$ on $\partial B_1$, a point
$\xi_0 \in \partial B_1$, and coordinate indices $i, j \in \operatorname{Fin} n$ such that
$\lim_{r \to 1^-} (1 - r^2)\,\partial_i \partial_j h(r \xi_0)$ fails to exist?
-/
theorem main :
    ∃ (n : ℕ), 2 ≤ n ∧
    ∃ (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (ξ₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      IsHarmonicOnUnitBall h ∧
      ContinuousOn h (Metric.closedBall 0 1) ∧
      IsC1OnUnitSphere φ ∧
      (∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h ζ = φ ζ) ∧
      ξ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      ¬ ∃ L : ℝ,
        Tendsto (fun r : ℝ => (1 - r ^ 2) * partialDeriv i (partialDeriv j h) (r • ξ₀))
          (𝓝[<] 1) (𝓝 L) := by
  sorry

end OMA.S_mo_495413
