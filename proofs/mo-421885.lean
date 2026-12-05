import OMAStatements.S_mo_421885
import Mathlib

open OMA.S_mo_421885

theorem OMA.solution : type_of% @OMA.S_mo_421885.main := by
  intro δ h M hM hδ η hη
  obtain ⟨c, hc, rfl, h⟩ := h
  have hlim : Order.IsSuccLimit c.ord := Cardinal.isSuccLimit_ord hc.aleph0_le
  let C : Set Ordinal := Set.Ioo η c.ord
  have hC : ClubIn c.ord C := by
    refine ⟨fun _ hx => hx.2, ?_, ?_⟩
    · intro a ha
      have hm : max a η < c.ord := max_lt ha hη
      refine ⟨Order.succ (max a η), ⟨?_, hlim.succ_lt hm⟩, ?_⟩
      · exact (le_max_right a η).trans_lt (Order.lt_succ (max a η))
      · exact (le_max_left a η).trans_lt (Order.lt_succ (max a η))
    · intro b hb hb0 hcof
      obtain ⟨ξ, hξ, _, hξb⟩ := hcof 0 (pos_of_ne_zero hb0)
      exact ⟨hξ.1.trans hξb, hb⟩
  obtain ⟨κ, hκ, hj⟩ := h C hC M hM hδ
  exact ⟨κ, hκ.1, hκ.2, hj⟩
