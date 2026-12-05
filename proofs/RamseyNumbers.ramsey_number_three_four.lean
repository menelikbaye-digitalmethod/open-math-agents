import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist

/-! A shared degree bound and transport of a clique prove the upper bound. -/

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from joshuadc11 (PR #13396), following TheWaler (PR #142).
open RamseyNumbers SimpleGraph

private def G8 : SimpleGraph (Fin 8) where
  Adj u v := Nat.dist u.1 v.1 = 1 ∨ Nat.dist u.1 v.1 = 4 ∨ Nat.dist u.1 v.1 = 7
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G8.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma hG8 : G8.CliqueFree 3 ∧ G8ᶜ.CliqueFree 4 := by unfold CliqueFree; decide +kernel

private lemma degree_lt {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k} (h : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : V) : G.degree v < k :=
  lt_of_not_ge fun le => hc.mono le _
    ⟨by simpa using G.isIndepSet_neighborSet_of_triangleFree h v, rfl⟩

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_four := by
  classical
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_, fun n hn => by_contra fun hlt =>
    (monotone_nat_of_le_succ (f := fun m => IsGraphRamsey m 3 4)
      (fun m => IsGraphRamsey.succ m 3 4) (by omega : n ≤ 8) hn) G8 hG8⟩
  have h6 : IsGraphRamsey 6 3 3 := by
    rintro K ⟨h, hc⟩
    have := degree_lt K h hc 0
    have hd := degree_lt Kᶜ hc (by simpa using h) 0
    rw [K.degree_compl, Fintype.card_fin] at hd
    omega
  rintro G ⟨hG, hGc⟩
  have hdeg (v : Fin 9) : G.degree v = 3 := by
    have := degree_lt G hG hGc v
    have hcu : Gᶜ.degree v < 6 := lt_of_not_ge fun h => by
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 6) (s := Gᶜ.neighborFinset v) (by simpa using h)
      refine h6 _ ⟨CliqueFree.comap (Embedding.comap f G).isContained hG, fun t ht => ?_⟩
      have hle : (G.comap f)ᶜ.map f ≤ Gᶜ :=
        (map_le_iff_le_comap _ _ _).2 fun _ _ ha =>
          (Embedding.complEquiv (Embedding.comap f G)).map_adj_iff.2 ha
      refine hGc _ ((ht.map.mono hle).insert (a := v) ?_)
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
      exact (Gᶜ.mem_neighborFinset _ _).1 (hf ⟨i, rfl⟩)
    rw [G.degree_compl, Fintype.card_fin] at hcu
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdeg] at hsum
  omega
