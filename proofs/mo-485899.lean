import OMAStatements.S_mo_485899
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation

/-!
A seven-vertex counterexample to CC_GEN, already with a one-vertex clique.
The source question's edits record that CC_GEN is false, following the
classical pseudosimilar-vertex construction cited there from Harary,
Graph Theory (1969), Figure 14.9. The explicit witness below was
constructed independently using that mechanism. This formalizes a known
negative answer; it does not address the separate conjecture CC_ONE.

Related Lean work by Deep Bhattacharjee and Ushashi Bhattacharya formalizes
a different, 63-vertex graph with three card types and five vertex orbits
for Kourovka Notebook 20.71(b):
https://github.com/anaxia-research/urban-chainsaw/tree/0ecee4ef93aba3e8ff6d7ae0dd7659162716700e/lean
That project's Graph, Cards and Main files contain no CC_GEN or simplicial
extension statement. The present proof uses its own seven-vertex witness
and Mathlib's finite graph API.

The two attached sets are {2,5,6} and {1,4,5}. Their extensions are isomorphic
by the permutation (0 7)(1 2 3)(4 5 6). In the base graph, vertex 5 is the
unique degree-two vertex and must be fixed. An automorphism carrying the
first set onto the second must carry vertex 2 to vertex 1 by their degrees.
But vertex 1 is adjacent to vertex 5 and vertex 2 is not, a contradiction.
-/

namespace OMA.S_mo_485899

private def neighbors : Fin 7 → Finset (Fin 7) :=
  ![{3, 4, 6}, {2, 3, 5, 6}, {1, 3, 4, 6},
    {0, 1, 2, 4, 5}, {0, 2, 3}, {1, 3}, {0, 1, 2}]

private def baseGraph : SimpleGraph (Fin 7) where
  Adj x y := y ∈ neighbors x
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel baseGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ neighbors x))

private def firstSet : Finset (Fin 7) := {2, 5, 6}
private def secondSet : Finset (Fin 7) := {1, 4, 5}

private instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (p : ℕ) :
    DecidableRel (simplicialExtension G A p).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [simplicialExtension] <;> infer_instance

private def extensionEquiv : (Fin 7 ⊕ Fin 1) ≃ (Fin 7 ⊕ Fin 1) where
  toFun := Sum.elim
    ![Sum.inr 0, Sum.inl 2, Sum.inl 3, Sum.inl 1,
      Sum.inl 5, Sum.inl 6, Sum.inl 4] (fun _ => Sum.inl 0)
  invFun := Sum.elim
    ![Sum.inr 0, Sum.inl 3, Sum.inl 1, Sum.inl 2,
      Sum.inl 6, Sum.inl 4, Sum.inl 5] (fun _ => Sum.inl 0)
  left_inv := by decide
  right_inv := by decide

private def extensionIso :
    simplicialExtension baseGraph firstSet 1 ≃g
      simplicialExtension baseGraph secondSet 1 where
  __ := extensionEquiv
  map_rel_iff' := by decide

private theorem no_base_iso :
    ¬ ∃ e : baseGraph ≃g baseGraph,
      ∀ x, x ∈ firstSet ↔ e x ∈ secondSet := by
  rintro ⟨e, h⟩
  have unique_two : ∀ v : Fin 7, baseGraph.degree v = 2 → v = 5 := by decide
  have unique_four_in_second : ∀ v : Fin 7,
      v ∈ secondSet → baseGraph.degree v = 4 → v = 1 := by decide
  have fix_five : e 5 = 5 :=
    unique_two (e 5) ((e.degree_eq 5).trans (by decide))
  have map_two : e 2 = 1 :=
    unique_four_in_second (e 2) ((h 2).mp (by decide))
      ((e.degree_eq 2).trans (by decide))
  have adjacent : baseGraph.Adj (e 2) (e 5) := by
    rw [map_two, fix_five]
    decide
  have forbidden : ¬ baseGraph.Adj 2 5 := by decide
  exact forbidden (e.map_rel_iff.mp adjacent)

end OMA.S_mo_485899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485899.main) := by
  intro h
  exact OMA.S_mo_485899.no_base_iso
    (h 7 1 (by decide) OMA.S_mo_485899.baseGraph
      OMA.S_mo_485899.firstSet OMA.S_mo_485899.secondSet
      ⟨OMA.S_mo_485899.extensionIso⟩)
