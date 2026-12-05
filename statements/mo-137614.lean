import Mathlib

/-!
# CW structures on mapping path spaces

Source: https://mathoverflow.net/questions/137614 (Vidit Nanda, 2013-07-24; CC BY-SA).
Credit: @Toolbloxindex

“Is there any hope whatsoever of imposing a (nice) CW structure on the homotopy limit of a dual diagram?” For every cellular map `g : X → Y` of finite CW complexes, the specified subspace of pairs `(x, γ)` with `γ(0) = g(x)` admits a CW structure.

Conventions: The input CW structures are Mathlib's `Topology.CWComplex` on the whole
of each Hausdorff space, with `Topology.RelCWComplex.Finite` requiring finitely many
cells in total. A cellular map is a continuous map preserving the skeleta in every
natural-number dimension, starting at dimension zero. Paths are Mathlib continuous
maps from the real unit interval with the compact-open topology on the map space.
The space of pairs has the subtype topology from the product. The conclusion
asks for a `Topology.CWComplex` on the whole of this space with that topology.
The parenthetical “nice” imposes no extra condition.

Not stated here: The mapping cylinder claim, the suggested subcomplex construction
from a CW structure on the full path space, the CW homotopy type of the space of
pairs, models using path classes, or factorization through a CW complex by a fibration.
-/

namespace OMA.S_mo_137614

open Topology

universe u v

/-- A continuous map is cellular if it sends each skeleton into the corresponding skeleton. -/
def IsCellular {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
    (g : C(X, Y)) : Prop :=
  ∀ n : ℕ, Set.MapsTo g
    (RelCWComplex.skeleton (Set.univ : Set X) n).carrier
    (RelCWComplex.skeleton (Set.univ : Set Y) n).carrier

/-- The mapping path space with the subspace topology from the product with the path space. -/
abbrev MappingPathSpace {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :=
  {p : X × C(↑unitInterval, Y) // p.2 0 = g p.1}

theorem main :
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
      [RelCWComplex.Finite (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set Y)]
      (g : C(X, Y)),
      (IsCellular g → Nonempty (CWComplex (Set.univ : Set (MappingPathSpace g)))) := by
  sorry

end OMA.S_mo_137614
