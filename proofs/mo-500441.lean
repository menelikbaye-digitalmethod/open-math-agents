import OMAStatements.S_mo_500441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500441.main := by
  intro R G _ σ τ _ _ _ p Hom A _ _ D X Xp versch t F V hvf hfv hp hd
  constructor
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨⟨F y, rfl⟩, ⟨V y, (hfv y).trans (hvf y).symm⟩⟩
  · have hi : Function.Injective (D versch) := by
      intro a b h
      obtain ⟨x, rfl⟩ := t.surjective a
      obtain ⟨y, rfl⟩ := t.surjective b
      rw [hd, hd] at h
      exact congrArg t (hp ((hvf x).symm.trans ((congrArg V h).trans (hvf y))))
    have hr (u : A Xp) : D versch u ∈ F.range := by
      obtain ⟨x, rfl⟩ := t.surjective u
      exact ⟨x, (hd x).symm⟩
    let d := (D versch).codRestrict F.range hr
    have hb : Function.Bijective d := by
      constructor
      · intro a b h
        exact hi (congrArg Subtype.val h)
      · intro z
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp z.property
        exact ⟨t x, Subtype.ext ((hd x).trans hx)⟩
    exact ⟨LinearEquiv.ofBijective d hb, fun _ => rfl⟩
