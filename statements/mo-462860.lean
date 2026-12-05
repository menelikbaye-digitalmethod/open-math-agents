import Mathlib

/-!
# Topology of D(Omega) (space of test functions)

Source: https://mathoverflow.net/questions/462860
Credit: @xor2k

The question (MathOverflow 462860) reads:
  I have seen two approaches to the topology of D(Omega):
  (i) Let K be a compact subset of Omega and consider the subset D_K(Omega) of test functions
  with support contained in K. This is a Frechet space with the topology given by uniform
  convergence of all derivatives. Now let K_1 ⊂ K_2 ⊂ ... be an exhaustion of Omega by compact
  subsets, and consider D(Omega) as the inductive limit of the spaces D_{K_i}(Omega).
  (ii) Let D'(Omega) be the dual space of D(Omega) in the following sense: the set of all linear
  functionals f : D(Omega) → R such that for each compact subset K of Omega there exists C > 0
  and m ∈ N_0 such that |f(phi)| ≤ C ‖phi‖_{C^m(K)} for all phi ∈ D(Omega) with support in K.
  Now equip D(Omega) with the weak topology, i.e. the initial topology
  sigma(D(Omega), D'(Omega)).
  It's not completely clear to me that these topologies are the same. Can anyone help?

What is stated: the claim that the two topologies are the same, for every open set Omega of
R^d (any dimension d). As a claim about all open sets it is false (the single answer on the
page shows that for Omega = R the topology (i) is not a weak topology at all), and the proof
file is a disproof.

Reading choices:
* Omega is an open subset of R^d, written `Ω : Opens (EuclideanSpace ℝ (Fin d))`; test
  functions are real valued, smooth, with compact support contained in Omega: Mathlib's
  `TestFunction Ω ℝ ⊤`.
* Topology (i) is Mathlib's canonical topology `TestFunction.topologicalSpace` on this space: the
  inductive limit of the spaces D_K(Omega) (K ranging over all compact subsets of Omega, which
  gives the same limit as an exhaustion K_1 ⊂ K_2 ⊂ ...) in the category of locally convex
  spaces, the usual meaning in distribution theory. (The inductive limit in the category of
  topological spaces is a finer topology; the answer is no for it as well.)
* ‖phi‖_{C^m(K)} is the largest of the sup norms over K of the derivatives of order 0, ..., m,
  each measured with the operator norm of the iterated Frechet derivative
  (`iteratedFDeriv`). Any other usual choice of the C^m(K) norm differs by constant factors
  and gives the same class D'(Omega).
* Support in K means closed support (`tsupport`) contained in K.
* The weak topology sigma(D(Omega), D'(Omega)) is the coarsest topology for which every element
  of D'(Omega) is continuous: the infimum of the topologies induced by these functionals.
-/

namespace OMA.S_mo_462860

/-- The `C^m(K)` norm of `φ`: the largest sup norm over `K` of the derivatives of order at most
`m`. -/
noncomputable def cmNorm {d : ℕ} (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨆ (i : Fin (m + 1)) (x : K), ‖iteratedFDeriv ℝ i φ x‖

/-- The elements of `D'(Ω)` in the sense of (ii): linear functionals on `D(Ω)` such that for
each compact `K ⊆ Ω` there are `C > 0` and `m` with `|f φ| ≤ C ‖φ‖_{C^m(K)}` for every test
function `φ` with support in `K`. -/
def IsDistribution {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : TestFunction Ω ℝ ⊤ →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ Ω →
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ φ : TestFunction Ω ℝ ⊤, tsupport φ ⊆ K →
      |f φ| ≤ C * cmNorm m K φ

/-- The weak topology `σ(D(Ω), D'(Ω))` of (ii). -/
noncomputable def weakTop {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace (TestFunction Ω ℝ ⊤) :=
  ⨅ f : {f : TestFunction Ω ℝ ⊤ →ₗ[ℝ] ℝ // IsDistribution f},
    TopologicalSpace.induced f.1 inferInstance

/-- The claim of the question: for every open set `Ω` of `ℝ^d`, the inductive limit topology (i)
on the space of test functions coincides with the weak topology (ii). -/
theorem main : ∀ (d : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
    TestFunction.topologicalSpace Ω ℝ ⊤ = weakTop Ω := by
  sorry

end OMA.S_mo_462860
