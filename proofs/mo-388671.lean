import OMAStatements.S_mo_388671

open OMA.S_mo_388671

theorem OMA.solution : type_of% @OMA.S_mo_388671.main := by
  classical
  intro S _ f
  refine ⟨fun g hg => ?_, fun c hc => ?_⟩
  · let e : S ↪ Assignment f := ⟨fun x => ⟨(x, g x), fun hx => by dsimp at hx; rw [← hg x, hx, hx]⟩,
      fun x y h => congrArg (·.1.1) h⟩
    refine ⟨Finset.univ.map e, ⟨fun p hp q hq hn => ?_, by simp⟩, fun p => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hq
      change x ≠ y ∧ (g x = y → g y = f x) ∧ (g y = x → g x = f y)
      exact ⟨fun he => hn (congrArg e he), fun h => h ▸ hg x, fun h => h ▸ hg y⟩
    · exact ⟨fun hp => by obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp; rfl,
        fun hp => Finset.mem_map.2 ⟨p.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl hp)⟩⟩
  · let s (p : Assignment f) := p.1.1
    have hi : Set.InjOn s c := fun p hp q hq h => by_contra fun hn => (hc.1 hp hq hn).1 h
    have hu : c.image s = Finset.univ := Finset.eq_univ_of_card _ ((Finset.card_image_of_injOn hi).trans hc.2)
    choose pair hm hs using fun x : S => Finset.mem_image.1 (hu.symm ▸ Finset.mem_univ x)
    let g (x : S) := (pair x).1.2
    refine ⟨g, ⟨fun x => ?_, fun p => ⟨fun hp => congrArg (·.1.2) (hi (hm p.1.1) hp (hs p.1.1)),
      fun h => Subtype.ext (Prod.ext (hs p.1.1) h) ▸ hm p.1.1⟩⟩,
      fun g' hg' => funext fun x => ?_⟩
    · by_cases he : g x = x
      · have hf := (pair x).2 (he.trans (hs x).symm)
        rw [show (pair x).1.1 = x from hs x] at hf
        exact (congrArg g he).trans (he.trans hf.symm)
      · have hne : pair x ≠ pair (g x) := fun h => he ((hs (g x)).symm.trans ((congrArg s h).symm.trans (hs x)))
        have h := (hc.1 (hm x) (hm (g x)) hne).2.1 (hs (g x)).symm
        rwa [show (pair x).1.1 = x from hs x] at h
    · have hx := (hg'.2 (pair x)).1 (hm x)
      rwa [show (pair x).1.1 = x from hs x] at hx
