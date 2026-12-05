import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-! Partition the 64 triples into eight classes of pairwise incomparable triples.
The base-eight digits below assign a class to each triple in lexicographic order.
Initial proof by Genbox, PR 396. -/

open Arxiv.«1609.08688»

abbrev Triple4 := Fin 3 → Fin 4

def classOf (a : Triple4) : Fin 8 :=
  Fin.ofNat 8 (896865412570444020642890616806738729929077829220864425984 /
    8 ^ (16 * (a 0).val + 4 * (a 1).val + (a 2).val))

set_option maxHeartbeats 0 in
lemma differentClasses : ∀ a b : Triple4, lt₂ a b → classOf a ≠ classOf b := by
  unfold lt₂
  decide +kernel

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four := by
  refine IsGreatest.csSup_eq ⟨⟨[![1,1,1], ![1,2,2], ![2,1,3], ![2,2,4], ![3,3,1], ![3,4,2],
    ![4,3,3], ![4,4,4]], by simp [Set.range_subset_iff, Fin.forall_fin_succ], by
      unfold IsIncreasing₂ lt₂; decide, rfl⟩, ?_⟩
  rintro _ ⟨s, hr, h, rfl⟩
  let shift (a : Fin 3 → ℕ) (i : Fin 3) : Fin 4 := Fin.ofNat 4 (a i - 1)
  have hs (a) (ha : a ∈ s) i : (shift a i).val + 1 = a i := by
    have hi := hr a ha ⟨i,rfl⟩
    simp [shift, Fin.ofNat] at hi ⊢
    omega
  have hd : (s.map (classOf ∘ shift)).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ h)
    intro a b ha hb hab
    obtain ⟨i,j,hij,hi,hj⟩ := hab
    apply differentClasses
    exact ⟨i,j,hij, by have := hs a ha i; have := hs b hb i; omega,
      by have := hs a ha j; have := hs b hb j; omega⟩
  simpa using hd.length_le_card
