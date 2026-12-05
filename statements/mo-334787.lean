import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Set valued version of Borsuk Ulam theorem

Source: https://mathoverflow.net/questions/334787

For every natural number $n$, the domain is the Euclidean unit sphere in
$\mathbb{R}^{2n+1}$, with antipode given by negation. The target of each map
is $\mathbb{R}^n$, represented by real tuples with the product topology,
which agrees with the Euclidean topology. The two values at a point form a
nonempty compact set, with coincident values giving a singleton. Continuity
is in the Hausdorff topology on these sets and is imposed only on the
set-valued map. The question asks whether its values agree at some antipodal pair.
-/

namespace OMA.S_mo_334787

/-- The Euclidean unit sphere of dimension `m`. -/
abbrev Sphere (m : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

/-- The unordered set formed by two values, allowing the values to coincide. -/
def pair {α : Type*} [TopologicalSpace α] (a b : α) :
    TopologicalSpace.NonemptyCompacts α :=
  ({a} : TopologicalSpace.NonemptyCompacts α) ⊔ {b}

theorem main :
    ∀ (n : ℕ) (f g : Sphere (2 * n) → Fin n → ℝ),
      Continuous (fun x => pair (f x) (g x)) →
      ∃ x : Sphere (2 * n), pair (f x) (g x) = pair (f (-x)) (g (-x)) := by sorry

end OMA.S_mo_334787
