import OMAStatements.S_mo_394527
import Mathlib
open OMA.S_mo_394527
private def region (s : C) := s ⊆ ({0,1} : C) ∨ s ⊆ ({2} : C)
private def labelS (s : C) : C := {x | (x = 0 ∧ ∃ y ∈ s, y ≠ 2) ∨ (x = 1 ∧ 2 ∈ s)}
private lemma lm {s t : C} (h : s ⊆ t) : labelS s ⊆ labelS t := by
  rintro x (⟨rfl,y,hy,hn⟩ | ⟨rfl,hy⟩)
  · exact Or.inl ⟨rfl,y,h hy,hn⟩
  · exact Or.inr ⟨rfl,h hy⟩
theorem OMA.solution : type_of% @OMA.S_mo_394527.main := by
  constructor
  · intro s t
    constructor
    · intro h x hx
      exact h {x} (Or.inl ⟨x,rfl⟩) (Set.singleton_subset_iff.mpr hx) (Set.mem_singleton x)
    · intro h a _ ha; exact ha.trans h
  · rintro ⟨Φ,h,gen⟩
    have allR := gen {s | region s} (by
      rintro a (⟨i,rfl⟩ | rfl)
      · fin_cases i <;> simp [region]
      · exact Or.inl (fun _ hx => hx)) (by
      intro w hw d hd
      change region (col w d)
      by_contra bad
      unfold region at bad
      simp only [Set.subset_def] at bad
      push_neg at bad
      obtain ⟨⟨x,hx,nx⟩,y,hy,ny⟩ := bad
      have ex : x = 2 := by fin_cases x <;> simp_all
      subst x
      obtain ⟨i,wi,hi⟩ := hx
      obtain ⟨j,wj,hj⟩ := hy
      let e : Diagram w := ⟨fun k => labelS (d.obj k),fun f => lm (d.mono f)⟩
      have cover : ({0,1} : C) ⊆ col w e := by
        apply Set.insert_subset_iff.mpr
        constructor
        · exact ⟨j,wj,Or.inl ⟨rfl,y,hj,by simpa using ny⟩⟩
        · exact Set.singleton_subset_iff.mpr ⟨i,wi,Or.inr ⟨rfl,hi⟩⟩
      obtain ⟨k,_,hk⟩ := h w hw e _ (Or.inr rfl) cover
      have p := hk (show (0 : Fin 3) ∈ ({0,1} : C) by simp)
      have q := hk (show (1 : Fin 3) ∈ ({0,1} : C) by simp)
      change (0 : Fin 3) ∈ labelS (d.obj k) at p
      change (1 : Fin 3) ∈ labelS (d.obj k) at q
      simp [labelS] at p q
      rcases hd k with hh | hh
      · have := hh q; simpa using this
      · obtain ⟨z,hz,hn⟩ := p; exact hn (hh hz))
    have hh := allR Set.univ
    change region Set.univ at hh
    rcases hh with hh | hh
    · simpa using hh (Set.mem_univ (2 : Fin 3))
    · simpa using hh (Set.mem_univ (0 : Fin 3))
