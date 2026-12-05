import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2

/-!
# Chain-splitting step for Erdős 1052 (H1 of `…R4.H1.R1.H1.R2.H1.R2`)

Given a finset `S` of naturals and any `f` with `f p < p` for `p ∈ S`, we must split `S`
into a set `T` on which `f` is injective and which is disjoint from its image, with
`#(f '' S) ≤ 2 * #T`.

Because `f p < p` on `S`, the functional graph of `f` on `S` is a forest whose edges run
from `x` to `f x < x`; every `x ∈ S` eventually reaches a value outside `S`.

The construction is a greedy scan of `S` in increasing order: an element `x` is put into
`T` exactly when `f x` is neither already a member of `T` nor the image of a member of
`T`. Since `f y = x` forces `y > x`, at the time `x` is scanned no already-scanned
element maps to `x`; this makes `T ∩ f '' T = ∅` automatic. We prove by induction on the
maximum element of `S` the strengthened invariant

  `T ⊆ S`,  `InjOn f T`,  `f '' S ⊆ T ∪ f '' T`,  `Disjoint T (f '' T)`,

which immediately gives the cardinality bound since `#(f '' T) = #T`.
-/

namespace OMAStep1052

/-- Greedy chain-splitting with the strengthened (covering) invariant. -/
theorem e (S : Finset ℕ) :
    ∀ (f : ℕ → ℕ), (∀ p ∈ S, f p < p) →
      ∃ T : Finset ℕ, T ⊆ S ∧ Set.InjOn f (T : Set ℕ) ∧
        (S.image f) ⊆ T ∪ T.image f ∧ Disjoint T (T.image f) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
      intro f _
      exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert a s hlt ih =>
      intro f hf
      -- hypotheses on the old part and on the new element
      have hfs : ∀ p ∈ s, f p < p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
      have hfa_lt : f a < a := hf a (Finset.mem_insert_self a s)
      have ha_notin : a ∉ s := fun h => absurd (hlt a h) (lt_irrefl a)
      obtain ⟨T, hTs, hinj, hcov, hdisj⟩ := ih f hfs
      by_cases hfa : f a ∈ T ∪ T.image f
      · -- `f a` is already covered: keep `T`
        refine ⟨T, ?_, hinj, ?_, hdisj⟩
        · intro x hx
          exact Finset.mem_insert_of_mem (hTs hx)
        · intro x hx
          rw [Finset.image_insert] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hfa
          · exact hcov hx'
      · -- `f a` is new: put `a` into `T`
        have hfa_img : f a ∉ T.image f := fun h => hfa (Finset.mem_union_right T h)
        have hfa_T : f a ∉ T := fun h => hfa (Finset.mem_union_left _ h)
        have ha_img : a ∉ T.image f := by
          intro h
          obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp h
          have hys : y ∈ s := hTs hy
          have hylt : y < a := hlt y hys
          have : f y < a := lt_trans (hfs y hys) hylt
          omega
        refine ⟨insert a T, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_self _ s
          · exact Finset.mem_insert_of_mem (hTs hx')
        · -- injectivity, from the definition of `InjOn`
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · rfl
          · exact absurd (hxy ▸ (Finset.mem_image.mpr ⟨y, hy', rfl⟩ : f y ∈ T.image f)) hfa_img
          · exact absurd (hxy ▸ (Finset.mem_image.mpr ⟨x, hx', rfl⟩ : f x ∈ T.image f)) hfa_img
          · exact hinj hx' hy' hxy
        · -- covering: `f '' S ⊆ T' ∪ f '' T'`
          intro x hx
          rw [Finset.image_insert] at hx
          rw [Finset.mem_union, Finset.image_insert]
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inr (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.mp (hcov hx') with hxT | hxT
            · exact Or.inl (Finset.mem_insert_of_mem hxT)
            · exact Or.inr (Finset.mem_insert_of_mem hxT)
        · -- disjointness
          rw [Finset.image_insert]
          refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
          · intro h
            rcases Finset.mem_insert.mp h with h' | h'
            · omega
            · exact ha_img h'
          · exact Finset.disjoint_insert_right.mpr ⟨hfa_T, hdisj⟩

end OMAStep1052

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2.H1 := by
  intro S f hf
  obtain ⟨T, hT, hinj, hcov, hdisj⟩ := OMAStep1052.e S f hf
  refine ⟨T, hT, hinj, hdisj, ?_⟩
  calc (S.image f).card ≤ (T ∪ T.image f).card := Finset.card_le_card hcov
    _ ≤ T.card + (T.image f).card := Finset.card_union_le T (T.image f)
    _ = T.card + T.card := by rw [Finset.card_image_of_injOn hinj]
    _ = 2 * T.card := by omega
