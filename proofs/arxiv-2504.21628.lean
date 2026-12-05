import OMAStatements.S_arxiv_2504_21628
import Mathlib

/-!
Counterexample on 5 vertices: arcs in both directions between `{0, 1}` and `{2, 3}`, and arcs from each of
`0, 1, 2, 3` into the sink `4`.

* The nonadjacent pairs are `{0, 1}` (common out-neighbour `2`) and `{2, 3}` (common out-neighbour `0`);
  each of `0, 1, 2, 3` has out-degree 3 and in-degree 2, so `d(u) = 5 = n`. Vertex `4` is adjacent to all.
* There is no directed 3-cycle (the digraph minus the sink is bipartite and the sink has no out-arc),
  so `D` is not pancyclic.
* `D` is not locally semicomplete: `0` and `1` are both in-neighbours of `4` but are not adjacent.
* `n = 5` is odd, so the vertex set has no two halves of equal size.
-/

namespace Arxiv250421628

open OMA.S_arxiv_2504_21628

def arc : Fin 5 → Fin 5 → Bool
  | 0, 2 => true | 0, 3 => true | 0, 4 => true
  | 1, 2 => true | 1, 3 => true | 1, 4 => true
  | 2, 0 => true | 2, 1 => true | 2, 4 => true
  | 3, 0 => true | 3, 1 => true | 3, 4 => true
  | _, _ => false

def D : Digraph (Fin 5) where
  Adj u v := arc u v = true

instance : DecidableRel D.Adj := fun u v => inferInstanceAs (Decidable (arc u v = true))

lemma loopless : ∀ v, ¬ D.Adj v v := by
  show ∀ v, ¬ arc v v = true
  decide

lemma cond : ∀ u, InNonadjacentPair D u → Fintype.card (Fin 5) ≤ deg D u := by
  rw [Fintype.card_fin]
  unfold InNonadjacentPair Adjacent deg
  show ∀ u : Fin 5, (∃ v, v ≠ u ∧ ¬ (arc u v = true ∨ arc v u = true) ∧
      ∃ w, (arc w u = true ∧ arc w v = true) ∨ (arc u w = true ∧ arc v w = true)) →
      5 ≤ (Finset.univ.filter (fun v => arc u v = true)).card +
        (Finset.univ.filter (fun v => arc v u = true)).card
  decide +kernel

lemma no_tri : ¬ HasCycleOfLength D 3 := by
  unfold HasCycleOfLength
  show ¬ ∃ f : Fin 3 → Fin 5, Function.Injective f ∧ ∀ i : Fin 3, arc (f i) (f (finRotate 3 i)) = true
  decide +kernel

end Arxiv250421628

open Arxiv250421628 OMA.S_arxiv_2504_21628 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21628.main) := by
  intro h
  rcases h (Fin 5) D (by simp) loopless cond with hp | ⟨hl, -⟩ | ⟨-, S, hS, -⟩
  · exact no_tri (hp 3 le_rfl (by simp))
  · have h01 := hl 4 0 1 (by decide) (Or.inr ⟨rfl, rfl⟩)
    revert h01
    show ¬ (arc 0 1 = true ∨ arc 1 0 = true)
    decide
  · rw [Fintype.card_fin] at hS
    omega
