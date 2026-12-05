import Mathlib

/-!
# Induced maps on hyperspace topologies

Source: https://mathoverflow.net/questions/283346 (Steve, 12 October 2017)
Credit: @sobrien032

Question (MathOverflow 283346, Steve, 2017).
“Is there a topology on $2^X$ (agreeing with the Hausdorff topology when $X$ is compact)
for continuous maps between spaces induce continuous maps between their associated
hyperspaces?”

`main` states the affirmative answer.

Conventions:
* `Closeds X` is Mathlib's type of all closed subsets of the topological space `X`, including
  the empty set. `closureImage f` takes the closure in the target of the ordinary image.
* The existential quantifier gives one assignment to topological spaces, depending on the
  underlying topology and fixed before the choice of any source, target, or continuous map.
  Both spaces range over arbitrary topological spaces in a common, arbitrary universe.
* The Hausdorff-metric comparison is read for compact metric spaces, where the question's
  Hausdorff metric is defined. Quantifying over metric structures checks every compatible
  metric because the assignment sees only its induced topology. The comparison topology is
  Mathlib's Hausdorff uniform topology on closed subsets. In a metric space this is the
  topology of the extended Hausdorff distance, which isolates the empty set and gives the
  ordinary Hausdorff topology on the nonempty closed subsets of a compact metric space.
* The earlier “for which topologies” motivates the final existence question, which asks
  for an example. The compact-subset and uniformly continuous cases are stated there as
  background. The invitation for references is bibliographic and carries no mathematical
  assertion. An earlier construction is due to Taras Banakh (https://mathoverflow.net/a/283416).
-/

namespace OMA.S_mo_283346

open TopologicalSpace
open scoped Topology

universe u v

/-- The closed image of a closed set is the closure of its set-theoretic image. -/
def closureImage {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (s : Closeds X) : Closeds Y :=
  Closeds.closure (f '' (s : Set X))

/-- There is a topology assignment with continuous closure-image maps and compact
metric Hausdorff agreement. -/
theorem main :
    ∃ τ : (X : Type u) → (t : TopologicalSpace X) → TopologicalSpace (@Closeds X t),
      (∀ (X Y : Type u) [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
        (f : C(X, Y)), Continuous[τ X tX, τ Y tY] (closureImage f)) ∧
      (∀ (X : Type u) [MetricSpace X] [CompactSpace X],
        τ X (inferInstance : TopologicalSpace X) =
          (@Closeds.uniformSpace X (inferInstance : UniformSpace X)).toTopologicalSpace) := by
  sorry

end OMA.S_mo_283346
