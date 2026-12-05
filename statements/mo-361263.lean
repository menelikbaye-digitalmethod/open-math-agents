import Mathlib

/-!
# Inclusion of H^1_0(Ω) ∩ C^k(Ω) in C^0 of the closure of Ω?

Source: https://mathoverflow.net/questions/361263
Credit: @xor2k

The question (MathOverflow 361263) reads:
  Let $\Omega\subset {\bf R}^d$ be a bounded domain with a Lipschitz boundary. Assume that a
  function $u$ is $C^k$ inside $\Omega$ and that $u$ also belongs to $H^1_0(\Omega)$. Can one
  conclude that $u$ is continuous on the closure $\overline{\Omega}$? (If necessary, one can
  assume $k=\infty$.)

The question text was taken from an April 2024 copy of the post. That copy contains no answers
(none was accepted); later answers were not available. So no answer is known to have settled it.

What is stated: the positive claim as asked ('one can conclude that u is continuous on the
closure'), for every dimension d and every bounded domain with Lipschitz boundary, with the
strongest smoothness hypothesis the post allows (k = ∞), which gives the weakest claim.

Reading choices:
* R^d is `EuclideanSpace ℝ (Fin d)`, with Lebesgue measure `volume`.
* Bounded domain: Ω is open, connected (in particular nonempty) and bounded.
* Lipschitz boundary (`LipschitzBoundary`): every boundary point p has a ball B(p, r), a unit
  vector e and a Lipschitz function g such that, inside the ball, Ω is exactly the set of points
  lying strictly below the graph of g in the direction e: x ∈ Ω iff ⟨e, x⟩ < g(x - ⟨e, x⟩ e).
  Here x - ⟨e, x⟩ e is the orthogonal projection of x on the hyperplane orthogonal to e, so this
  is the usual definition (Ω is locally the subgraph of a Lipschitz function in suitable
  orthonormal coordinates); g is taken on the whole space, only its values on that hyperplane
  matter.
* u is a real function on R^d (only its values on Ω matter) which is C^∞ on the open set Ω.
* Sobolev spaces are not in Mathlib. `MemH10 Ω u` says that u belongs to H^1_0(Ω) in the
  usual sense (closure of the test functions C_c^∞(Ω) in the H^1 norm): there are smooth
  functions φ_n with compact support contained in Ω and a field G (which is then the weak
  gradient of u) such that ∫_Ω |φ_n - u|^2 → 0 and ∫_Ω |∇φ_n - G|^2 → 0. The integrals are
  lower Lebesgue integrals of the squared norms (`‖·‖ₑ` is the norm as an extended nonnegative
  real); the derivative `fderiv ℝ (φ n) x` is the differential, a linear form whose operator
  norm is the Euclidean length of the gradient.
* 'u is continuous on the closure': u, a function on Ω, extends to a continuous function on the
  closure of Ω, i.e. there is v, continuous on the closure, equal to u on Ω.
-/

namespace OMA.S_mo_361263

open Filter Topology Metric Set MeasureTheory
open scoped ContDiff

/-- Ω has a Lipschitz boundary: near every boundary point, Ω is the set of points strictly below
the graph of a Lipschitz function, in the direction of some unit vector e. -/
def LipschitzBoundary {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
    ∃ (K : NNReal) (g : EuclideanSpace ℝ (Fin d) → ℝ), LipschitzWith K g ∧
      ∀ x ∈ ball p r, (x ∈ Ω ↔ inner ℝ e x < g (x - inner ℝ e x • e))

/-- u belongs to H^1_0(Ω): u is the limit, in the H^1(Ω) norm, of smooth functions with compact
support contained in Ω; G is the limit of their gradients (the weak gradient of u). -/
def MemH10 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  ∃ (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)),
    (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => ∫⁻ x in Ω, ‖φ n x - u x‖ₑ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ x in Ω, ‖fderiv ℝ (φ n) x - G x‖ₑ ^ 2) atTop (𝓝 0)

/-- Every function that is smooth inside a bounded Lipschitz domain Ω of R^d and belongs to
H^1_0(Ω) extends continuously to the closure of Ω. -/
theorem main : ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → LipschitzBoundary Ω →
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ u Ω → MemH10 Ω u →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure Ω) ∧ ∀ x ∈ Ω, v x = u x := by
  sorry

end OMA.S_mo_361263
