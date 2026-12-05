import OMAStatements.S_arxiv_1905_04761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761.main := by
  intro V _ _ L _proper j hj hjn
  constructor
  · intro h s hs
    obtain ⟨hne, hnot⟩ := hs
    have hcs : s.card = Fintype.card V - sᶜ.card := by
      rw [Finset.card_compl]; have := Finset.card_le_univ s; omega
    have hle : sᶜ.card ≤ Fintype.card V := Finset.card_le_univ _
    have hge : j + 1 ≤ sᶜ.card := by
      by_contra hlt
      replace hlt : sᶜ.card ≤ j := by omega
      obtain ⟨u, htu, hu⟩ := Finset.exists_superset_card_eq (s := sᶜ) (n := j)
        (by omega) (by simpa using hjn)
      have huL : u ∈ L := h u hu
      have hmem : u ∈ L.faces := huL
      have := (L.isRelLowerSet_faces hmem).2 htu (Finset.nonempty_iff_ne_empty.mpr hne)
      exact hnot this
    have hcs2 : s.card + sᶜ.card = Fintype.card V := by
      rw [Finset.card_compl]; have := Finset.card_le_univ s; omega
    omega
  · intro h s hs
    by_contra hsL
    have hsne : s ≠ ∅ := by
      intro he; rw [he] at hs; simp at hs; omega
    have hmem : sᶜ ∈ OMA.S_arxiv_1905_04761.dualFaces L := by
      refine ⟨?_, ?_⟩ <;> simpa using ‹_›
    have := h _ hmem
    have hcs2 : s.card + sᶜ.card = Fintype.card V := by
      rw [Finset.card_compl]; have := Finset.card_le_univ s; omega
    omega
