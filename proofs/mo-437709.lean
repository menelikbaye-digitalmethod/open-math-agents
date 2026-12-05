import OMAStatements.S_mo_437709
import Mathlib

open OMA.S_mo_437709

theorem key (F : Finset (Finset ℕ)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    2 * (F.offDiag.filter (fun p => ¬ (p.1 ∩ p.2).Nonempty)).card ≤
      (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card := by
  set Dj := F.offDiag.filter (fun p => ¬ (p.1 ∩ p.2).Nonempty) with hDj
  set I := F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) with hI
  have ne : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    rcases Finset.eq_empty_or_nonempty A with h | h
    · exact absurd (h ▸ hA) h0
    · exact h
  have memD : ∀ p ∈ Dj, p.1 ∈ F ∧ p.2 ∈ F ∧ Disjoint p.1 p.2 := by
    intro p hp
    rw [hDj, Finset.mem_filter, Finset.mem_offDiag] at hp
    refine ⟨hp.1.1, hp.1.2.1, ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hp.2
  let f : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (p.1, p.1 ∪ p.2)
  let g : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p => (p.1 ∪ p.2, p.1)
  have hne : ∀ p ∈ Dj, p.1 ≠ p.1 ∪ p.2 := by
    intro p hp heq
    obtain ⟨h1, h2, hd⟩ := memD p hp
    have hsub : p.2 ⊆ p.1 := by rw [heq]; exact Finset.subset_union_right
    have : p.2 = ∅ := by
      rw [← Finset.disjoint_self_iff_empty]
      exact Finset.disjoint_of_subset_left hsub hd
    exact h0 (this ▸ h2)
  have finj : Set.InjOn f Dj := by
    intro p hp q hq h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨-, -, hdp⟩ := memD p hp
    obtain ⟨-, -, hdq⟩ := memD q hq
    have e2 : p.2 = q.2 := by
      rw [← Finset.union_sdiff_cancel_left hdp, ← Finset.union_sdiff_cancel_left hdq, h.2, h.1]
    exact Prod.ext h.1 e2
  have ginj : Set.InjOn g Dj := by
    intro p hp q hq h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨-, -, hdp⟩ := memD p hp
    obtain ⟨-, -, hdq⟩ := memD q hq
    have e2 : p.2 = q.2 := by
      rw [← Finset.union_sdiff_cancel_left hdp, ← Finset.union_sdiff_cancel_left hdq, h.1, h.2]
    exact Prod.ext h.2 e2
  have fsub : Dj.image f ⊆ I := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, -⟩ := memD p hp
    rw [hI, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨h1, hU _ h1 _ h2, hne p hp⟩, ?_⟩
    show (p.1 ∩ (p.1 ∪ p.2)).Nonempty
    rw [Finset.inter_eq_left.mpr Finset.subset_union_left]
    exact ne _ h1
  have gsub : Dj.image g ⊆ I := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, -⟩ := memD p hp
    rw [hI, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨hU _ h1 _ h2, h1, fun h => hne p hp h.symm⟩, ?_⟩
    show ((p.1 ∪ p.2) ∩ p.1).Nonempty
    rw [Finset.inter_eq_right.mpr Finset.subset_union_left]
    exact ne _ h1
  have disj : Disjoint (Dj.image f) (Dj.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.mp hx'
    simp only [f, g, Prod.mk.injEq] at hpq
    obtain ⟨-, hq2, hdq⟩ := memD q hq
    have hsub : q.2 ⊆ q.1 := by
      intro y hy
      have : y ∈ p.1 := by rw [← hpq.1]; exact Finset.mem_union_right _ hy
      rw [hpq.2]; exact Finset.mem_union_left _ this
    have : q.2 = ∅ := by
      rw [← Finset.disjoint_self_iff_empty]
      exact Finset.disjoint_of_subset_left hsub hdq
    exact h0 (this ▸ hq2)
  have c1 := Finset.card_image_of_injOn finj
  have c2 := Finset.card_image_of_injOn ginj
  have := Finset.card_le_card (Finset.union_subset fsub gsub)
  rw [Finset.card_union_of_disjoint disj, c1, c2] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_437709.main := by
  refine ⟨?_, ?_⟩
  · intro F hU h0
    have hk := key F hU h0
    have hs := Finset.card_filter_add_card_filter_not
      (s := F.offDiag) (fun p : Finset ℕ × Finset ℕ => (p.1 ∩ p.2).Nonempty)
    omega
  · refine ⟨{{0}, {1}, {0, 1}}, ?_, ?_, ?_, ?_⟩ <;> decide
