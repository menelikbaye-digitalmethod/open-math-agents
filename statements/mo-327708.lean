import Mathlib

/-!
# Bounds for the number of edges in an Alperin diagram

Source: https://mathoverflow.net/questions/327708
Credit: @harryxo

An Alperin diagram with `n` vertices has at most `⌊n²/4⌋` edges. If the
module is semisimple the diagram is edgeless. A complete diagram can have
at most two vertices, including for modules over finite group algebras.

Formalization notes

* In the sense of Alperin's Diagrams for modules, the submodules are
  represented by the lower sets of the directed diagram under reachability.
  The order is oriented from lower factors to higher factors. The edges
  are its cover relations, as in the no-shortcut condition cited in the
  source. Accordingly the diagram is represented by its finite vertex poset
  and an order isomorphism from the lower sets to the submodule lattice.
* Each vertex stands for one composition factor. Labels are unnecessary for
  counting diagram edges. Edges are counted in the undirected Hasse graph.
* The bound applies whenever the module has an Alperin diagram. The
  semisimple case includes finite group algebras when the group order is
  nonzero in the field, by Maschke's theorem.
-/

namespace OMA.S_mo_327708

theorem main : ∀ (k A M V : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] [Fintype V] [PartialOrder V]
    (_diagram : LowerSet V ≃o Submodule A M),
    (SimpleGraph.hasse V).edgeSet.ncard ≤ Fintype.card V ^ 2 / 4 ∧
    (IsSemisimpleModule A M → SimpleGraph.hasse V = ⊥) ∧
    (SimpleGraph.hasse V = ⊤ → Fintype.card V ≤ 2) := by
  sorry

end OMA.S_mo_327708
