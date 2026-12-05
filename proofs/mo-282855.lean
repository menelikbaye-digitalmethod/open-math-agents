import OMAStatements.S_mo_282855

open Set OMA.S_mo_282855

namespace KatetovCounting

abbrev Code := ℕ ≃ ℕ × ℚ × ℚ

def interval (p : ℚ × ℚ) : Set ℝ := Ioo (p.1 : ℝ) (p.2 : ℝ)

def covered (e : Code) (I : NatIdeal) (B : Set ℝ) (Y : Set ℕ) : Prop :=
  ∃ A ∈ I, ∃ F : Set ℝ, F.Finite ∧ F ⊆ B ∧
    ∀ y ∈ Y, (e y).1 ∈ A ∨ ∃ z ∈ F, z ∈ interval (e y).2

def family (e : Code) (I : NatIdeal) (B : Set ℝ) : NatIdeal where
  carrier := covered e I B
  lower' := by
    intro Y Z hYZ
    rintro ⟨A,hA,F,hF,hFB,hZ⟩
    exact ⟨A,hA,F,hF,hFB,fun y hy => hZ y (hYZ hy)⟩
  nonempty' := ⟨∅,∅,I.bot_mem,∅,finite_empty,empty_subset _,by simp⟩
  directed' := by
    rintro Y ⟨A,hA,F,hF,hFB,hY⟩ Z ⟨A',hA',F',hF',hFB',hZ⟩
    refine ⟨Y ∪ Z,⟨A ∪ A',Order.Ideal.sup_mem hA hA',F ∪ F',hF.union hF',
      union_subset hFB hFB',?_⟩,subset_union_left,subset_union_right⟩
    intro y hy
    rcases hy with hy | hy
    · rcases hY y hy with h | ⟨z,hz,h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨z,Or.inl hz,h⟩
    · rcases hZ y hy with h | ⟨z,hz,h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨z,Or.inr hz,h⟩

lemma family_mem (e : Code) (I : NatIdeal) (B : Set ℝ) :
    family e I B ∈ katetovClass I := by
  constructor
  · refine ⟨fun y => (e y).1,fun A hA => ⟨A,hA,∅,finite_empty,empty_subset _,?_⟩⟩
    exact fun y hy => Or.inl hy
  · refine ⟨fun n => e.symm (n,0,0),?_⟩
    rintro Y ⟨A,hA,F,hF,hFB,hY⟩
    refine I.lower ?_ hA
    intro n hn
    have hh := hY _ hn
    simpa [interval] using hh

lemma detects (e : Code) {I : NatIdeal} (hI : I ≠ ⊤) (B : Set ℝ) (x : ℝ) :
    {y | x ∈ interval (e y).2} ∈ family e I B ↔ x ∈ B := by
  constructor
  · rintro ⟨A,hA,F,hF,hFB,h⟩
    by_contra hxb
    have hxf : x ∈ Fᶜ := fun hx => hxb (hFB hx)
    obtain ⟨U,hU,hxU,hsub⟩ :=
      Real.isTopologicalBasis_Ioo_rat.isOpen_iff.mp hF.isClosed.isOpen_compl x hxf
    simp only [mem_iUnion,mem_singleton_iff] at hU
    obtain ⟨l,r,_,rfl⟩ := hU
    have hA' : A ≠ univ := fun ha => (Order.Ideal.isProper_of_ne_top hI).top_notMem (show (univ : Set ℕ) ∈ I from ha ▸ hA)
    obtain ⟨n,hn⟩ : ∃ n, n ∉ A := by simpa [eq_univ_iff_forall] using hA'
    have hh := h (e.symm (n,l,r)) (by simpa [interval] using hxU)
    simp only [Equiv.apply_symm_apply] at hh
    obtain ⟨z,hz,hzU⟩ := hh.resolve_left hn
    exact hsub hzU hz
  · intro hx
    exact ⟨∅,I.bot_mem,{x},finite_singleton _,singleton_subset_iff.mpr hx,
      fun y hy => Or.inr ⟨x,rfl,hy⟩⟩

end KatetovCounting

open KatetovCounting Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_282855.main := by
  intro I
  constructor
  · rintro rfl
    apply mk_set_eq_one_iff.mpr
    refine ⟨⊤,?_⟩
    ext J
    constructor
    · rintro ⟨⟨f,hf⟩,_⟩
      have hall : (univ : Set ℕ) ∈ J := by simpa using hf univ (by trivial)
      exact top_unique (fun A _ => J.lower (subset_univ A) hall)
    · rintro rfl
      exact ⟨⟨id,fun _ h => h⟩,⟨id,fun _ h => h⟩⟩
  · intro hI
    obtain ⟨e⟩ : Nonempty Code := nonempty_equiv_of_countable
    let f (B : Set ℝ) : katetovClass I := ⟨family e I B,family_mem e I B⟩
    have hf : Function.Injective f := by
      intro B B' h
      have he : family e I B = family e I B' := congrArg Subtype.val h
      ext x
      rw [← detects e hI B x,he,detects]
      exact hI
    apply le_antisymm
    · have H := (mk_set_le (katetovClass I)).trans
          (mk_le_of_injective (SetLike.coe_injective : Function.Injective ((↑) : NatIdeal → Set (Set ℕ))))
      simpa only [mk_set,mk_nat,Cardinal.continuum] using H
    · simpa only [mk_set,mk_real] using mk_le_of_injective hf
