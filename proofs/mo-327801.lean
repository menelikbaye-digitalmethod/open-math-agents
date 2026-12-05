import OMAStatements.S_mo_327801

namespace OMA.MO327801

open Set Topology

universe u

/-- The underlying set: a copy of the reals. -/
def Pt : Type := ℝ

/-- The distinguished point. -/
def zero : Pt := (0 : ℝ)

/-- Another point. -/
def one : Pt := (1 : ℝ)

lemma one_ne_zero' : one ≠ zero := by
  change (1 : ℝ) ≠ 0
  norm_num

lemma not_countable_univ' : ¬ (univ : Set Pt).Countable := Cardinal.not_countable_real

/-- Open sets: empty, everything, or co-countable sets avoiding `zero`. -/
def Op (U : Set Pt) : Prop := U = ∅ ∨ U = univ ∨ (zero ∉ U ∧ Uᶜ.Countable)

instance instTop : TopologicalSpace Pt where
  IsOpen := Op
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | ⟨hs0, hsc⟩
    · left; exact empty_inter t
    · rw [univ_inter]; exact ht
    · rcases ht with rfl | rfl | ⟨ht0, htc⟩
      · left; exact inter_empty s
      · rw [inter_univ]; exact Or.inr (Or.inr ⟨hs0, hsc⟩)
      · right; right
        refine ⟨fun h => hs0 h.1, ?_⟩
        rw [compl_inter]; exact hsc.union htc
  isOpen_sUnion S h := by
    by_cases hz : zero ∈ ⋃₀ S
    · obtain ⟨s, hsS, hzs⟩ := hz
      rcases h s hsS with rfl | rfl | ⟨h0, _⟩
      · exact absurd hzs (notMem_empty _)
      · right; left; exact eq_univ_of_univ_subset (subset_sUnion_of_mem hsS)
      · exact absurd hzs h0
    · by_cases he : ⋃₀ S = ∅
      · left; exact he
      · obtain ⟨x, s, hsS, hxs⟩ := nonempty_iff_ne_empty.2 he
        rcases h s hsS with rfl | rfl | ⟨h0, hc⟩
        · exact absurd hxs (notMem_empty _)
        · exact absurd ⟨univ, hsS, mem_univ _⟩ hz
        · right; right
          exact ⟨hz, hc.mono (compl_subset_compl.2 (subset_sUnion_of_mem hsS))⟩

lemma isOpen_iff' (U : Set Pt) : IsOpen U ↔ Op U := Iff.rfl

instance : CompactSpace Pt := ⟨isCompact_of_finite_subcover fun U hU hcov => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ zero))
  rcases (isOpen_iff' _).1 (hU i) with h | h | ⟨h0, _⟩
  · rw [h] at hi; exact absurd hi (notMem_empty _)
  · exact ⟨{i}, by simp [h]⟩
  · exact absurd hi h0⟩

lemma finite_of_compact {S : Set Pt} (hS : IsCompact S) (h0 : zero ∉ S) : S.Finite := by
  by_contra hinf
  let f : ℕ → Pt := fun n => (Set.Infinite.natEmbedding S hinf n : Pt)
  have hfS : ∀ n, f n ∈ S := fun n => (Set.Infinite.natEmbedding S hinf n).2
  have hfinj : Function.Injective f := fun a b hab =>
    (Set.Infinite.natEmbedding S hinf).injective (Subtype.ext hab)
  let U : ℕ → Set Pt := fun n => (insert zero (range f \ {f n}))ᶜ
  have hUo : ∀ n, IsOpen (U n) := fun n => by
    refine (isOpen_iff' _).2 (Or.inr (Or.inr ⟨fun h => h (mem_insert _ _), ?_⟩))
    simp only [U, compl_compl]
    exact ((countable_range f).mono sdiff_subset).insert zero
  have hcov : S ⊆ ⋃ n, U n := by
    intro s hs
    rw [mem_iUnion]
    by_cases hr : s ∈ range f
    · obtain ⟨n, rfl⟩ := hr
      refine ⟨n, ?_⟩
      simp only [U, mem_compl_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, not_or, not_and,
        not_not]
      exact ⟨fun h => h0 (by rw [← h]; exact hs), fun _ => trivial⟩
    · refine ⟨0, ?_⟩
      simp only [U, mem_compl_iff, mem_insert_iff, mem_sdiff, not_or, not_and]
      exact ⟨fun h => h0 (by rw [← h]; exact hs), fun h => absurd h hr⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hUo hcov
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  have hmem := ht (hfS n)
  simp only [mem_iUnion] at hmem
  obtain ⟨i, hi, hni⟩ := hmem
  simp only [U, mem_compl_iff, mem_insert_iff, mem_sdiff, mem_range, mem_singleton_iff, not_or,
    not_and, not_not] at hni
  have hin : n = i := hfinj (hni.2 ⟨n, rfl⟩)
  exact hn (hin ▸ hi)

theorem not_quot {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (q : K → Pt)
    (hq : Topology.IsQuotientMap q) : False := by
  have hY : IsOpen ({zero}ᶜ : Set Pt) :=
    (isOpen_iff' _).2 (Or.inr (Or.inr ⟨by simp, by rw [compl_compl]; exact countable_singleton _⟩))
  have hpre : IsOpen (q ⁻¹' {one}) := by
    rw [isOpen_iff_forall_mem_open]
    intro k hk
    have hk' : q k = one := hk
    obtain ⟨N, hNc, hkN, hNY⟩ := exists_compact_subset (hY.preimage hq.continuous)
      (show k ∈ q ⁻¹' {zero}ᶜ by simp [hk', one_ne_zero'])
    have hSc : IsCompact (q '' N) := hNc.image hq.continuous
    have hS0 : zero ∉ q '' N := by
      rintro ⟨x, hx, hx0⟩
      exact hNY hx hx0
    have hSf := finite_of_compact hSc hS0
    let G : Set Pt := (insert zero (q '' N \ {one}))ᶜ
    have hG : IsOpen G := by
      refine (isOpen_iff' _).2 (Or.inr (Or.inr ⟨fun h => h (mem_insert _ _), ?_⟩))
      simp only [G, compl_compl]
      exact (hSf.sdiff.countable).insert zero
    refine ⟨interior N ∩ q ⁻¹' G, ?_, isOpen_interior.inter (hG.preimage hq.continuous),
      ⟨hkN, ?_⟩⟩
    · rintro x ⟨hxN, hxG⟩
      simp only [G, mem_preimage, mem_compl_iff, mem_insert_iff, mem_sdiff, mem_image,
        mem_singleton_iff, not_or, not_and, not_not] at hxG
      exact hxG.2 ⟨x, interior_subset hxN, rfl⟩
    · simp [G, hk', one_ne_zero']
  have h1 : IsOpen ({one} : Set Pt) := hq.isOpen_preimage.1 hpre
  rcases (isOpen_iff' _).1 h1 with h | h | ⟨_, hc⟩
  · exact singleton_ne_empty _ h
  · have hz : zero ∈ ({one} : Set Pt) := h ▸ mem_univ _
    exact one_ne_zero' (mem_singleton_iff.1 hz).symm
  · apply not_countable_univ'
    rw [← union_compl_self {one}]
    exact (countable_singleton _).union hc

end OMA.MO327801

theorem OMA.solution : type_of% @OMA.S_mo_327801.main :=
  ⟨OMA.MO327801.Pt, inferInstance, inferInstance,
    fun _ _ _ _ q hq => OMA.MO327801.not_quot q hq⟩
