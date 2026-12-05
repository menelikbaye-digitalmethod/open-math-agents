import OMAStatements.S_mo_490911

open Set

theorem OMA.solution : type_of% @OMA.S_mo_490911.main := by
  letI : TopologicalSpace (Option Bool) := {
    IsOpen := fun U => none ∈ U → U = univ
    isOpen_univ := fun _ => rfl
    isOpen_inter := fun s t hs ht h => by rw [hs h.1,ht h.2,inter_univ]
    isOpen_sUnion := fun S h hz => by
      obtain ⟨U,hU,hu⟩ := mem_sUnion.mp hz
      exact eq_univ_of_subset (subset_sUnion_of_mem hU) (h U hU hu) }
  have tip (S : Set (Option Bool)) : none ∈ closure S ↔ S.Nonempty := by
    constructor
    · intro h
      obtain ⟨y,_,hs⟩ := mem_closure_iff.mp h univ isOpen_univ trivial
      exact ⟨y,hs⟩
    · intro h
      apply mem_closure_iff.mpr
      intro U hU hz
      simpa [show U=univ from hU hz] using h
  have pt (b : Bool) (S : Set (Option Bool)) : some b ∈ closure S ↔ some b ∈ S := by
    refine ⟨fun h => ?_,fun h => subset_closure h⟩
    obtain ⟨y,rfl,hy⟩ := mem_closure_iff.mp h {some b} (fun h => by cases h) rfl
    exact hy
  refine ⟨Option Bool,inferInstance,?_,?_⟩
  · rintro A B C ha hb hc (x|x) ⟨⟨bc,ac⟩,ab⟩
    · rw [tip] at bc ac ab ⊢
      by_cases a : none∈A
      · simpa [show A=univ from ha a] using bc
      by_cases b : none∈B
      · simpa [show B=univ from hb b] using ac
      by_cases c : none∈C
      · simpa [show C=univ from hc c] using ab
      obtain ⟨x,hx,hx'⟩ := ab
      obtain ⟨y,hy,hy'⟩ := ac
      obtain ⟨z,hz,hz'⟩ := bc
      rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> rcases z with _|(_|_) <;>
        first | contradiction | exact ⟨some false,⟨by assumption,by assumption⟩,by assumption⟩
              | exact ⟨some true,⟨by assumption,by assumption⟩,by assumption⟩
    · rw [pt] at bc ac ab ⊢
      exact ⟨ab,bc.2⟩
  · intro ed
    let S : Set (Option Bool) := {some true}
    have hs : IsOpen S := fun h => by cases h
    have openCl := ed.open_closure S hs
    have un : closure S = univ := openCl ((tip _).2 (singleton_nonempty _))
    have h : some false ∈ closure S := by simp [un]
    exact (by decide : some false ∉ ({some true} : Set (Option Bool))) ((pt _ _).1 h)
