import OMAStatements.S_mo_287565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hM
  classical
  set s : Finset (Fin n × Fin n) := Finset.univ.offDiag with hs
  set T : Finset G := Finset.univ.erase 0 with hT
  let P : G → Finset (Fin n × Fin n) := fun t => s.filter (fun p => x p.2 - x p.1 = t)
  have hsum : s.card = ∑ t ∈ T, (P t).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [hs, Finset.mem_coe, Finset.mem_offDiag] at hp
    simp only [hT, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    exact hp.2.2 (x.injective (sub_eq_zero.mp h)).symm
  have hscard : s.card = n * (n - 1) := by
    rw [hs, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hTne : T.Nonempty := by
    refine ⟨x ⟨1, by omega⟩ - x ⟨0, by omega⟩, ?_⟩
    simp only [hT, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    have := x.injective (sub_eq_zero.mp h)
    simp [Fin.ext_iff] at this
  obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun t => (P t).card) hTne
  have hTcard : T.card = Fintype.card G - 1 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hle : ∑ u ∈ T, (P u).card ≤ T.card * (P t).card := by
    have := Finset.sum_le_card_nsmul T (fun u => (P u).card) (P t).card htmax
    simpa using this
  have ht0 : t ≠ 0 := by
    simp only [hT, Finset.mem_erase] at htT; exact htT.1
  refine ⟨t, P t, ht0, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [P, Finset.mem_filter] at hp
    rw [← hp.2]; abel
  · intro p hp q hq h
    simp only [P, Finset.mem_coe, Finset.mem_filter] at hp hq
    have h2 : x p.2 = x q.2 := by
      rw [← sub_add_cancel (x p.2) (x p.1), ← sub_add_cancel (x q.2) (x q.1), hp.2, hq.2, h]
    exact Prod.ext h (x.injective h2)
  · intro p hp q hq h
    simp only [P, Finset.mem_coe, Finset.mem_filter] at hp hq
    have h1 : x p.1 = x q.1 := by
      have e1 : x p.1 = x p.2 - t := by rw [← hp.2]; abel
      have e2 : x q.1 = x q.2 - t := by rw [← hq.2]; abel
      rw [e1, e2, h]
    exact Prod.ext (x.injective h1) h
  · intro p hp
    simp only [P, Finset.mem_filter, hs, Finset.mem_offDiag] at hp
    exact hp.1.2.2
  · intro p hp q hq
    simp only [P, Finset.mem_filter] at hp hq
    apply hM
    have e1 : x p.2 = x p.1 + t := by rw [← hp.2]; abel
    have e2 : x q.2 = x q.1 + t := by rw [← hq.2]; abel
    rw [e1, e2]; abel
  · rw [← hscard, hsum, ← hTcard]; exact hle
