import OMAStatements.S_mo_368779
import Mathlib

open OMA.S_mo_368779 in
theorem OMA.S_mo_368779.cover_aux {α : Type} [DecidableEq α] (l : List α) (hl : ∀ x, x ∈ l)
    (s : Finset α) : s ∈ (l.sublists.map List.toFinset) := by
  rw [List.mem_map]
  refine ⟨l.filter (fun x => decide (x ∈ s)), List.mem_sublists.2 List.filter_sublist, ?_⟩
  ext x
  simp [hl x]

open OMA.S_mo_368779 in
theorem OMA.S_mo_368779.reach_iff_aux {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = true ↔ Path E a b := by
  unfold reach
  rw [List.all_eq_true]
  constructor
  · intro h
    classical
    have hS := h ((Finset.univ : Finset (Fin n)).filter (fun x => Path E a x))
      (OMA.S_mo_368779.cover_aux _ (fun x => List.mem_finRange x) _)
    simp only [decide_eq_true_eq] at hS
    have := hS ⟨by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl, fun x y hx hxy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Relation.ReflTransGen.tail hx hxy⟩
    simpa using this
  · intro hp S _
    simp only [decide_eq_true_eq]
    rintro ⟨haS, hcl⟩
    unfold Path at hp
    induction hp with
    | refl => exact haS
    | tail _ hxy ih => exact hcl _ _ ih hxy

open OMA.S_mo_368779 in
theorem OMA.S_mo_368779.mem_candidates_aux {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) (E : Edges n) :
    E ∈ candidates A B N ↔ Feasible A B N E := by
  unfold candidates Feasible
  rw [List.mem_filter]
  simp only [decide_eq_true_eq, OMA.S_mo_368779.reach_iff_aux, Bool.eq_false_iff, ne_eq]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨OMA.S_mo_368779.cover_aux _ ?_ _, h⟩
    intro x
    rcases x with ⟨u, v⟩
    rw [List.pair_mem_product]
    exact ⟨List.mem_finRange _, List.mem_finRange _⟩

open OMA.S_mo_368779 in
theorem OMA.S_mo_368779.score_aux {n : ℕ} (E : Edges n) : score E = interactions E := by
  unfold score interactions
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [OMA.S_mo_368779.reach_iff_aux]

open OMA.S_mo_368779 in
theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by
  intro n N A B _ _ _ _
  refine ⟨?_, ?_⟩
  · unfold best
    rw [List.argmax_eq_none]
    constructor
    · intro h ⟨E, hE⟩
      have := (OMA.S_mo_368779.mem_candidates_aux A B N E).2 hE
      rw [h] at this
      simp at this
    · intro h
      by_contra hne
      obtain ⟨E, hE⟩ := List.exists_mem_of_ne_nil _ hne
      exact h ⟨E, (OMA.S_mo_368779.mem_candidates_aux A B N E).1 hE⟩
  · intro E hE
    have hEc : E ∈ candidates A B N := List.argmax_mem hE
    refine ⟨(OMA.S_mo_368779.mem_candidates_aux A B N E).1 hEc, fun F hF => ?_⟩
    have hFc := (OMA.S_mo_368779.mem_candidates_aux A B N F).2 hF
    have := List.le_of_mem_argmax hFc hE
    rw [OMA.S_mo_368779.score_aux, OMA.S_mo_368779.score_aux] at this
    exact this
