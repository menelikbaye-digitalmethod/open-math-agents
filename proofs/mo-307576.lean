import OMAStatements.S_mo_307576
import Mathlib

open Finset OMA.S_mo_307576

theorem OMA.solution : type_of% @OMA.S_mo_307576.main := by
  constructor
  · intro n m b S hb
    let candidates : Finset (Finset (Fin n)) := univ.powerset.filter (·.card < b)
    have hn : candidates.Nonempty := ⟨∅, by simp [candidates, hb]⟩
    obtain ⟨u, hu, huMax⟩ := candidates.exists_max_image
      (fun v => (containedIndices S v).card) hn
    have huSmall : u.card < b := (mem_filter.mp hu).2
    have hus : (containedIndices S u).biUnion S ⊆ u := biUnion_subset.2 fun i hi => (mem_filter.1 hi).2
    refine ⟨u, huSmall, (card_le_card hus).trans_lt huSmall, ?_⟩
    intro T hT
    have hTc : T.biUnion S ∈ candidates := by simp [candidates, hT]
    have hSub : T ⊆ containedIndices S (T.biUnion S) := fun i hi =>
      mem_filter.2 ⟨mem_univ _, subset_biUnion_of_mem S hi⟩
    exact (card_le_card hSub).trans (huMax _ hTc)
  · intro n k E hn hE
    constructor
    · rintro ⟨C, hC, hCE⟩
      let F := C.powersetCard 2
      refine ⟨F, hCE, ?_, ?_⟩
      · simp [F, hC]
      · have h := card_le_card (biUnion_subset.2 fun e he => (mem_powersetCard.1 he).1 : F.biUnion id ⊆ C)
        omega
    · rintro ⟨F, hFE, hF, hU⟩
      obtain ⟨C, hUC, _, hC⟩ :=
        exists_subsuperset_card_eq (n := k) (t := (univ : Finset (Fin n)))
          (subset_univ (F.biUnion id)) (by omega) (by simpa using hn)
      refine ⟨C, hC, ?_⟩
      have hSub : F ⊆ C.powersetCard 2 := fun e he =>
        mem_powersetCard.2 ⟨(subset_biUnion_of_mem id he).trans hUC, hE e (hFE he)⟩
      have hEq : F = C.powersetCard 2 :=
        eq_of_subset_of_card_le hSub (by simpa [card_powersetCard, hC] using hF)
      exact hEq ▸ hFE
