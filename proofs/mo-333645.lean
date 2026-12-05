import OMAStatements.S_mo_333645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333645.main := by
  intro G _ _ _ T p ε hT hp hnorm hmass
  classical
  let B (c : G) := T.image (fun z => c + z)
  let good (C : Finset G) := ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (B c) (B d)
  let S := Finset.univ.filter good
  have hs : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [S, good]
  obtain ⟨C, hCS, hmax⟩ := Finset.exists_max_image S Finset.card hs
  have hgood : good C := (Finset.mem_filter.mp hCS).2
  have hcover (x : G) : ∃ c ∈ C, ∃ a ∈ T, ∃ b ∈ T, x = c + a - b := by
    by_cases hx : x ∈ C
    · obtain ⟨a, ha⟩ := hT
      exact ⟨x, hx, a, ha, a, ha, by abel⟩
    · by_contra h
      have hd (c : G) (hc : c ∈ C) : Disjoint (B x) (B c) := by
        apply Finset.disjoint_left.mpr
        intro y hy hy'
        obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
        obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp hy'
        apply h
        refine ⟨c, hc, a, ha, b, hb, ?_⟩
        have : x + b = c + a := hby.trans hay.symm
        exact eq_sub_iff_add_eq.mpr this
      have hi : good (insert x C) := by
        intro c hc d hd' hcd
        simp only [Finset.mem_insert] at hc hd'
        rcases hc with rfl | hc
        · rcases hd' with rfl | hd'
          · exact (hcd rfl).elim
          · exact hd d hd'
        · rcases hd' with rfl | hd'
          · exact (hd c hc).symm
          · exact hgood c hc d hd' hcd
      have hle := hmax (insert x C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [Finset.card_insert_of_notMem hx] at hle
      omega
  refine ⟨C, hgood, ?_, ?_⟩
  · let f : G × (G × G) → G := fun v => v.1 + v.2.1 - v.2.2
    have he : (C ×ˢ (T ×ˢ T)).image f = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      obtain ⟨c, hc, a, ha, b, hb, hx⟩ := hcover x
      exact Finset.mem_image.mpr ⟨(c, a, b), by simp [hc, ha, hb], hx.symm⟩
    have hh := Finset.card_image_le (s := C ×ˢ (T ×ˢ T)) (f := f)
    rw [he] at hh
    simpa [Finset.card_product, pow_two] using hh
  · intro c hc
    have he : Finset.univ.filter (fun z => c + z ∉ T.image (fun w => c + w)) = Finset.univ \ T := by
      ext z
      simp
    rw [he]
    have hsum := Finset.sum_sdiff (f := p) (Finset.subset_univ T)
    rw [hnorm] at hsum
    linarith
