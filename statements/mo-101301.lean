import Mathlib

/-!
# Continuous positive-definite function with prescribed support

Source: https://mathoverflow.net/questions/101301 (Simone Virili, 4 July 2012)
Credit: @sobrien032

Question (MathOverflow 101301). Consider a (locally) compact Abelian group G and a compact
neighborhood $C$ of the identity ($0$) of $G$. Is it possible to find a non-trivial (i.e.,
$\phi(0)\neq 0$) continuous, positive (with real non-negative image), positive-definite and
absolutely integrable function $\phi :G\to \mathbb C$ (in symbols
$\phi\in L^1(G)^+\cap P(G)$) whose support (the closure in $G$ of the set of points with
non-zero image) is contained in $C$?

As I do not need a solution for all the compact neighborhoods but only for a cofinal subset of
the family of such neighborhoods (ordered by inclusion) we can restrict to symmetric neighborhoods
(i.e., $C=-C$).
For such $C$, my idea was to find a compact symmetric neighborhood $C'\subseteq C$ such that
$C'+C'\subseteq C$ and take as $\phi$ the convolution of $\chi_{C'}$ with itself.
Since $\chi_{C'}(x)=\overline{\chi_{C'}(-x)}$, one easily obtains that $\phi$ is
positive-definite. It is also easily verified that $\phi$ is absolutely integrable and
positive. What about continuity? Does this work?

`main` states the affirmative answer to existence and to the indicator-convolution construction.

Conventions
* The group is Hausdorff and locally compact in the usual LCA convention, written additively.
  The measure is any regular additive Haar measure on its Borel sets.
* A neighborhood of zero means membership in `𝓝 0`. Symmetry of the inner neighborhood `K`
  means `-K = K` and `K + K` is its pointwise sumset. The target neighborhood `C` is arbitrary,
  as in the opening question. The smaller symmetric neighborhoods are cofinal under shrinking,
  so this also covers the symmetric restriction the asker says would suffice.
* The indicator of `K` has complex value 1 on `K` and 0 elsewhere. Its self-convolution at `x` is
  the integral of the product of the indicator values at `t` and `x - t` with respect to Haar
  measure, using complex multiplication.
* The witness is a pointwise function. Continuity is topological, positivity means zero imaginary
  part and nonnegative real part everywhere, and nontriviality means a nonzero value at zero.
  Absolute integrability is Mathlib's `Integrable` and `tsupport` is the closure of the nonzero set.
* Positive definiteness means that the matrix with entries `φ (x j - x i)` is positive
  semidefinite for every natural number `n` and every tuple `x : Fin n → G`. This tests all
  complex coefficient vectors and allows repeated points.
* The construction clause asserts existence of an admissible `K` and verifies the proposed
  function for every admissible `K`. The asker's motivation and informal verification are
  background. Both mathematical questions are stated.
-/

namespace OMA.S_mo_101301

open MeasureTheory Set
open scoped Topology Pointwise ComplexOrder

/-- The properties requested of the function supported in the given neighborhood. -/
def Qualifies {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (C : Set G) (φ : G → ℂ) : Prop :=
  Continuous φ ∧ φ 0 ≠ 0 ∧ (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) ∧ Integrable φ μ ∧
    tsupport φ ⊆ C ∧ ∀ (n : ℕ) (x : Fin n → G),
      Matrix.PosSemidef (fun i j => φ (x j - x i) : Matrix (Fin n) (Fin n) ℂ)

/-- The required geometric conditions on an inner neighborhood for the construction. -/
def Admissible {G : Type*} [AddCommGroup G] [TopologicalSpace G] (C K : Set G) : Prop :=
  IsCompact K ∧ K ∈ 𝓝 (0 : G) ∧ -K = K ∧ K ⊆ C ∧ K + K ⊆ C

open Classical in
/-- The self-convolution of the complex-valued indicator of the inner neighborhood. -/
noncomputable def indicatorConvolution {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (K : Set G) : G → ℂ :=
  MeasureTheory.convolution (K.indicator (fun _ => (1 : ℂ)))
    (K.indicator (fun _ => (1 : ℂ))) (ContinuousLinearMap.mul ℂ ℂ) μ

/-- A witness exists, and the proposed construction works for every admissible neighborhood. -/
theorem main : ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] (C : Set G),
    IsCompact C → C ∈ 𝓝 (0 : G) →
      (∃ φ : G → ℂ, Qualifies μ C φ) ∧
      (∃ K : Set G, Admissible C K) ∧
      (∀ K : Set G, Admissible C K → Qualifies μ C (indicatorConvolution μ K)) := by
  sorry

end OMA.S_mo_101301
