import OMAStatements.S_mo_479255
import Mathlib

open OMA.S_mo_479255

namespace OMA.P_mo_479255

private theorem card_remaining {p : ℕ} {arity : Fin p → ℕ}
    {external : Finset (HalfEdge arity)}
    {edges : Finset (HalfEdge arity × HalfEdge arity)}
    (h : IsFeynmanGraph external edges) :
    (Finset.univ \ external).card = edges.card + edges.card := by
  obtain ⟨_, hFirst, hSecond, hDisjoint, hCover⟩ := h
  rw [← hCover, Finset.card_union_of_disjoint hDisjoint,
    Finset.card_image_of_injOn hFirst, Finset.card_image_of_injOn hSecond]

private theorem no_pairing (p : ℕ) (arity : Fin p → ℕ) (hEven : ∀ k, Even (arity k))
    (external : Finset (HalfEdge arity)) (hOdd : Odd external.card) :
    ¬ ∃ edges, IsFeynmanGraph external edges := by
  rintro ⟨edges, hGraph⟩
  choose half hHalf using hEven
  have hTotal : (Finset.univ : Finset (HalfEdge arity)).card =
      (∑ k, half k) + (∑ k, half k) := by
    simp only [Finset.card_univ, HalfEdge, Fintype.card_sigma, Fintype.card_fin]
    simp only [hHalf, Finset.sum_add_distrib]
  have hCount := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ external)
  rw [card_remaining hGraph, hTotal] at hCount
  obtain ⟨k, hk⟩ := hOdd
  omega

end OMA.P_mo_479255

theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  let arity : Fin 2 → ℕ := fun _ => 2
  let external : Finset (HalfEdge arity) := {⟨0, 0⟩}
  refine ⟨2, arity, external, by decide, fun _ => by decide, ?_, ?_⟩
  · refine ⟨⟨0, 1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    decide
  · exact OMA.P_mo_479255.no_pairing 2 arity (fun _ => ⟨1, rfl⟩) external
      (by simpa [external] using (show Odd (1 : ℕ) from ⟨0, rfl⟩))
