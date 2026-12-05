import OMAStatements.S_mo_326332
import Mathlib

namespace OMA.W256c

theorem delta {α : Type} [DecidableEq α] : ∀ (k : ℕ) (F : Set (Finset α)), F.Infinite →
    (∀ s ∈ F, s.card ≤ k) → ∃ T ⊆ F, T.Infinite ∧ ∃ R : Finset α,
      T.Pairwise (fun s t => s ∩ t = R) := by
  intro k
  induction k with
  | zero =>
    intro F hF hk
    exfalso
    apply hF
    apply (Set.finite_singleton (∅ : Finset α)).subset
    intro s hs
    simpa using hk s hs
  | succ k ih =>
    intro F hF hk
    by_cases h : ∃ a, {s | s ∈ F ∧ a ∈ s}.Infinite
    · obtain ⟨a, ha⟩ := h
      set F' := {s | s ∈ F ∧ a ∈ s}
      have hinj : Set.InjOn (fun s : Finset α => s.erase a) F' := by
        intro s hs t ht hst
        have := congrArg (insert a) hst
        simp only [Finset.insert_erase hs.2, Finset.insert_erase ht.2] at this
        exact this
      obtain ⟨T', hT'G, hT'inf, R, hR⟩ := ih ((fun s : Finset α => s.erase a) '' F')
        (ha.image hinj) (by
          rintro _ ⟨s, hs, rfl⟩
          rw [Finset.card_erase_of_mem hs.2]
          have := hk s hs.1
          omega)
      have hnot : ∀ t ∈ T', a ∉ t := by
        intro t ht
        obtain ⟨s, _, rfl⟩ := hT'G ht
        simp
      refine ⟨insert a '' T', ?_, ?_, insert a R, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hT'G ht
        rw [Finset.insert_erase hs.2]
        exact hs.1
      · apply hT'inf.image
        intro s hs t ht hst
        have := congrArg (fun u => u.erase a) hst
        simp only [Finset.erase_insert (hnot s hs), Finset.erase_insert (hnot t ht)] at this
        exact this
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
        have hne : s ≠ t := fun e => hst (by rw [e])
        rw [← Finset.insert_inter_distrib, hR hs ht hne]
    · simp only [not_exists, Set.not_infinite] at h
      obtain ⟨M, hM⟩ := zorn_subset {T : Set (Finset α) | T ⊆ F ∧
          T.Pairwise (fun s t => s ∩ t = ∅)} (by
        intro c hc hchain
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · intro x hx
          obtain ⟨T, hT, hxT⟩ := hx
          exact (hc hT).1 hxT
        · rw [Set.pairwise_sUnion hchain.directedOn]
          intro T hT
          exact (hc hT).2)
      refine ⟨M, hM.prop.1, ?_, ∅, hM.prop.2⟩
      intro hMfin
      have hbad : (⋃ t ∈ M, ⋃ a ∈ (t : Set α), {s | s ∈ F ∧ a ∈ s}).Finite :=
        hMfin.biUnion (fun t _ => t.finite_toSet.biUnion (fun a _ => h a))
      obtain ⟨s, hsF, hs⟩ := (hF.diff (hbad.union hMfin)).nonempty
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hs
      have hmem : insert s M ∈ {T : Set (Finset α) | T ⊆ F ∧
          T.Pairwise (fun s t => s ∩ t = ∅)} := by
        refine ⟨Set.insert_subset hsF hM.prop.1, ?_⟩
        rw [Set.pairwise_insert]
        refine ⟨hM.prop.2, ?_⟩
        intro t ht _
        have hd : s ∩ t = ∅ := by
          ext a
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro has hat
          exact hs.1 t ht a hat ⟨hsF, has⟩
        refine ⟨hd, ?_⟩
        rw [Finset.inter_comm]; exact hd
      have := hM.eq_of_subset hmem (Set.subset_insert s M)
      apply hs.2
      rw [this]; exact Set.mem_insert s M

end OMA.W256c

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  classical
  intro P _ F k hF hk
  let φ : P → Finset P := fun x => if h : (Set.Iic x).Finite then h.toFinset else ∅
  have hφ : ∀ x ∈ F, (φ x : Set P) = Set.Iic x ∧ (φ x).card ≤ k := by
    intro x hx
    obtain ⟨s, hs, hsk⟩ := hk x hx
    have hfin : (Set.Iic x).Finite := by rw [← hs]; exact s.finite_toSet
    have : φ x = s := by
      simp only [φ, dif_pos hfin]
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset, hs]
    rw [this]; exact ⟨hs, hsk⟩
  have hinj : Set.InjOn φ F := by
    intro x hx y hy hxy
    have := congrArg (fun s : Finset P => (s : Set P)) hxy
    simp only [(hφ x hx).1, (hφ y hy).1] at this
    exact Set.Iic_inj.mp this
  obtain ⟨T', hT'sub, hT'inf, R, hR⟩ := OMA.W256c.delta k (φ '' F) (hF.image hinj)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hφ x hx).2)
  set T := F ∩ φ ⁻¹' T'
  have hTimg : φ '' T = T' := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := hT'sub ht
      exact ⟨x, ⟨hx, ht⟩, rfl⟩
  have hTinf : T.Infinite := by
    intro hT
    apply hT'inf
    rw [← hTimg]
    exact hT.image φ
  have key : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Set.Iic (x ⊓ y) = (R : Set P) := by
    intro x hx y hy hxy
    have hne : φ x ≠ φ y := fun e => hxy (hinj hx.1 hy.1 e)
    have := hR hx.2 hy.2 hne
    rw [← Set.Iic_inter_Iic, ← (hφ x hx.1).1, ← (hφ y hy.1).1, ← Finset.coe_inter, this]
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hTinf.nontrivial
  refine ⟨T, Set.inter_subset_left, hTinf, x0 ⊓ y0, ?_⟩
  intro x hx y hy hxy
  apply Set.Iic_inj.mp
  rw [key x hx y hy hxy, key x0 hx0 y0 hy0 hxy0]
