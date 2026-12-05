import FormalConjectures.Wikipedia.RamseyNumbers

/-!
Greenwood and Gleason, *Combinatorial Relations and Chromatic Graphs* (1955),
https://doi.org/10.4153/CJM-1955-001-4.

The upper bound uses the degree and parity argument in the previous Left to
Solve proof of this target. For the Paley graph lower bound, Mathlib enumerates
only the four-element vertex sets, with no separate clique-search algorithm.
-/

open SimpleGraph Finset RamseyNumbers

namespace OMA.Ramsey44

private lemma twoRamsey (l : ℕ) : IsGraphRamsey l 2 l := fun G ⟨hg, hc⟩ => by
  rw [cliqueFree_two] at hg
  subst G
  exact hc univ ⟨fun _ _ _ _ h => by simpa using h, by simp⟩

private lemma degree_lt {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r k l) (hG : G.CliqueFree (k + 1)) (hGc : Gᶜ.CliqueFree l)
    (v : Fin n) : G.degree v < r := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (s := G.neighborFinset v) (α := Fin r) (by simpa using h)
  exact hR (G.comap e) ⟨fun s hs => hG (insert v (s.map e)) <|
    (IsNClique.mono (map_comap_le e G) hs.map).insert fun w hw => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hw
      exact (G.mem_neighborFinset v _).mp (he ⟨i, rfl⟩),
    CliqueFree.comap (Embedding.complEquiv (Embedding.comap e G)).isContained hGc⟩

private lemma nonneighbors_lt {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r l k) (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree (l + 1))
    (v : Fin n) : n - 1 - G.degree v < r := by
  classical
  have h := degree_lt Gᶜ hR hGc (by simpa using hG) v
  simpa [degree_compl] using h

private lemma r33 : IsGraphRamsey 6 3 3 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd := degree_lt G (twoRamsey 3) hG hGc 0
  have hn := nonneighbors_lt G (twoRamsey 3) hG hGc 0
  omega

private lemma r34 : IsGraphRamsey 9 3 4 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd (v : Fin 9) : G.degree v = 3 := by
    have hu := degree_lt G (twoRamsey 4) hG hGc v
    have hn := nonneighbors_lt G r33 hG hGc v
    omega
  have hs := G.sum_degrees_eq_twice_card_edges
  simp [hd] at hs
  omega

private lemma upper : IsGraphRamsey 18 4 4 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd := degree_lt G r34 hG hGc 0
  have hn := nonneighbors_lt G r34 hG hGc 0
  omega

private abbrev paley : SimpleGraph (Fin 17) :=
  circulantGraph {1, 2, 4, 8, 9, 13, 15, 16}

private lemma cliqueFree_of_four_sets (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (h : ((univ : Finset (Fin 17)).powersetCard 4).filter
      (G.IsNClique 4) = ∅) : G.CliqueFree 4 := by
  intro s hs
  exact (filter_eq_empty_iff.mp h)
    (mem_powersetCard.mpr ⟨subset_univ _, hs.card_eq⟩) hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma lower : ¬ IsGraphRamsey 17 4 4 := fun h => h paley
  ⟨cliqueFree_of_four_sets paley (by decide +kernel),
   cliqueFree_of_four_sets paleyᶜ (by decide +kernel)⟩

end OMA.Ramsey44

open OMA.Ramsey44 in
theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_four_four := by
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨upper, fun n hn => ?_⟩
  by_contra! h
  exact lower (monotone_nat_of_le_succ (f := fun m => IsGraphRamsey m 4 4)
    (fun m => IsGraphRamsey.succ m 4 4) (show n ≤ 17 by omega) hn)
