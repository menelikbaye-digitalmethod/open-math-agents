import Mathlib

/-!
# Is every analytic space σ-homogeneous? (arXiv:2403.14378)

Source: https://arxiv.org/abs/2403.14378
Credit: Sudharsan Rajendiran

The abstract (all spaces separable metrizable) proves that
every finite-dimensional analytic space is `σ`-homogeneous, and records as an open problem whether
every analytic space is `σ`-homogeneous. The abstract poses this as an open question without a
conjectured answer; we state the affirmative direction (the one the finite-dimensional result
supports). We state the open question, not the paper's finite-dimensional theorem.

Conventions:
* A topological space is homogeneous if for all points `x, y` there is a self-homeomorphism
  sending `x` to `y`; a subset is homogeneous if it is so in the subspace topology.
* A space is `σ`-homogeneous if it is a countable union of homogeneous subspaces.
* An analytic space is a separable metrizable space homeomorphic to an analytic subset of a
  Polish space (equivalently, empty or a continuous image of the Baire space `ℕ^ℕ`). Every
  separable metrizable space embeds in a Polish space (the Hilbert cube), so it suffices to
  quantify over analytic subsets `A` of Polish spaces, using Mathlib's `MeasureTheory.AnalyticSet`.
-/

namespace OMA.S_arxiv_2403_14378

/-- A subset `S` of a topological space is homogeneous (in the subspace topology): for any two
points of `S` some self-homeomorphism of `S` maps the first to the second. -/
def IsHomogeneousSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ x y : S, ∃ h : S ≃ₜ S, h x = y

/-- A subset `A` is `σ`-homogeneous: it is a countable union of homogeneous subspaces. -/
def IsSigmaHomogeneous {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (⋃ n, S n) = A ∧ ∀ n, IsHomogeneousSet (S n)

/-- Affirmative answer to the open problem: every analytic subset of a Polish space (that is,
every analytic space) is `σ`-homogeneous. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    MeasureTheory.AnalyticSet A → IsSigmaHomogeneous A := by sorry

end OMA.S_arxiv_2403_14378
