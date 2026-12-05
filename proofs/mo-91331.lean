import OMAStatements.S_mo_91331
import Mathlib

namespace OMA.W278C

open Finset

lemma achieve {X : Type} [DecidableEq X] (L : List (Finset X)) (hL : L.Nodup) (s : Finset X) :
    ∃ P : Finset (Finset X), P.card = OMA.S_mo_91331.packingRec L s ∧ (∀ a ∈ P, a ∈ L) ∧
      (∀ a ∈ P, a ⊆ s) ∧ (P : Set (Finset X)).PairwiseDisjoint id := by
  induction L generalizing s with
  | nil => exact ⟨∅, by simp [OMA.S_mo_91331.packingRec], by simp, by simp, by simp⟩
  | cons a rest ih =>
    have hnd := (List.nodup_cons.mp hL)
    obtain ⟨har, hrest⟩ := hnd
    by_cases has : a ⊆ s
    · by_cases hle : OMA.S_mo_91331.packingRec rest (s \ a) + 1 ≤ OMA.S_mo_91331.packingRec rest s
      · obtain ⟨P, h1, h2, h3, h4⟩ := ih hrest s
        refine ⟨P, ?_, fun b hb => List.mem_cons_of_mem _ (h2 b hb), h3, h4⟩
        simp only [OMA.S_mo_91331.packingRec, has, if_true]
        rw [h1]; omega
      · obtain ⟨P, h1, h2, h3, h4⟩ := ih hrest (s \ a)
        have haP : a ∉ P := fun h => har (h2 a h)
        refine ⟨insert a P, ?_, ?_, ?_, ?_⟩
        · simp only [OMA.S_mo_91331.packingRec, has, if_true]
          rw [card_insert_of_notMem haP, h1]; omega
        · intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 b hb)
        · intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact has
          · exact (h3 b hb).trans sdiff_subset
        · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using haP)]
          refine ⟨h4, fun j hj => ?_⟩
          exact ((subset_sdiff.mp (h3 j hj)).2).symm
    · obtain ⟨P, h1, h2, h3, h4⟩ := ih hrest s
      refine ⟨P, ?_, fun b hb => List.mem_cons_of_mem _ (h2 b hb), h3, h4⟩
      simp only [OMA.S_mo_91331.packingRec, has, if_false]
      exact h1

lemma bound {X : Type} [DecidableEq X] (L : List (Finset X)) (hL : L.Nodup) (s : Finset X)
    (P : Finset (Finset X)) (h2 : ∀ a ∈ P, a ∈ L) (h3 : ∀ a ∈ P, a ⊆ s)
    (h4 : (P : Set (Finset X)).PairwiseDisjoint id) :
    P.card ≤ OMA.S_mo_91331.packingRec L s := by
  induction L generalizing s P with
  | nil =>
    have : P = ∅ := eq_empty_of_forall_notMem (fun a ha => by simpa using h2 a ha)
    subst this; simp
  | cons a rest ih =>
    obtain ⟨har, hrest⟩ := List.nodup_cons.mp hL
    by_cases haP : a ∈ P
    · have has : a ⊆ s := h3 a haP
      simp only [OMA.S_mo_91331.packingRec, has, if_true]
      have := ih hrest (s \ a) (P.erase a)
        (fun b hb => by
          obtain ⟨hba, hbP⟩ := mem_erase.mp hb
          rcases List.mem_cons.mp (h2 b hbP) with h | h
          · exact absurd h hba
          · exact h)
        (fun b hb => by
          obtain ⟨hba, hbP⟩ := mem_erase.mp hb
          exact subset_sdiff.mpr ⟨h3 b hbP, h4 (by simpa using hbP) (by simpa using haP) hba⟩)
        (h4.subset (by simp))
      rw [← card_erase_add_one haP]
      omega
    · have := ih hrest s P
        (fun b hb => by
          rcases List.mem_cons.mp (h2 b hb) with h | h
          · subst h; exact absurd hb haP
          · exact h) h3 h4
      simp only [OMA.S_mo_91331.packingRec]
      split_ifs <;> omega

end OMA.W278C

theorem OMA.solution : type_of% @OMA.S_mo_91331.main := by
  intro X _ _ _ k α _ _ ed _
  have hnd := Finset.nodup_toList (OMA.S_mo_91331.candidates (X := X) k α ed)
  constructor
  · obtain ⟨P, h1, h2, h3, h4⟩ := OMA.W278C.achieve _ hnd Finset.univ
    refine ⟨P, h1, fun a ha => ?_, h4⟩
    have := Finset.mem_toList.mp (h2 a ha)
    classical
    unfold OMA.S_mo_91331.candidates at this
    simpa using this
  · rintro m ⟨P, rfl, h2, h4⟩
    apply OMA.W278C.bound _ hnd _ P _ (fun a _ => Finset.subset_univ a) h4
    intro a ha
    rw [Finset.mem_toList]
    classical
    unfold OMA.S_mo_91331.candidates
    simpa using h2 a ha
