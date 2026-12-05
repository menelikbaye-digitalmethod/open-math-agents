import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite

/-!
# The good cover conjecture for topological manifolds

Left to Solve: https://lefttosolve.com/p/mo-506106
Original discussion: https://mathoverflow.net/questions/506106
Precise TOP formulation: https://mathoverflow.net/questions/165850

This file states the TOP branch for manifolds without boundary, not the
smooth/PL versions or the weaker contractible-intersections problem.
-/

namespace OMA.S_mo_506106

universe u

/-- A topological chart near each point, with image open in real coordinate
space. Hausdorffness and second countability are imposed on the conjecture. -/
def LocallyEuclidean (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ (U : Set M) (V : Set (Fin n → ℝ)),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- A locally finite open cover whose nonempty finite intersections are
homeomorphic to an open n-ball (equivalently, to all of ℝ^n). We use a
set of open subsets as the cover index so that covers of arbitrary size
are allowed. -/
def HasGoodCover (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ C : Set (Set M),
    (∀ U ∈ C, IsOpen U) ∧
    (∀ x : M, ∃ U ∈ C, x ∈ U) ∧
    LocallyFinite (fun U : C => (U : Set M)) ∧
    (∀ F : Finset C, F.Nonempty →
      let intersection : Set M := {x | ∀ U ∈ F, x ∈ (U : Set M)}
      intersection.Nonempty → Nonempty (intersection ≃ₜ (Fin n → ℝ)))

/-- An affirmative answer to the good cover question in dimension n. -/
def GoodCoverInDimension (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → HasGoodCover n M

/-- The general TOP good cover conjecture. -/
def goodCoverConjecture : Prop :=
  ∀ n : ℕ, GoodCoverInDimension.{u} n

/-- The four-dimensional instance singled out in the precise source. -/
def goodCoverConjectureDimensionFour : Prop :=
  GoodCoverInDimension.{u} 4

/-- Statement placeholder only; no proof is claimed. -/
theorem main : goodCoverConjecture.{u} := by
  sorry

end OMA.S_mo_506106
