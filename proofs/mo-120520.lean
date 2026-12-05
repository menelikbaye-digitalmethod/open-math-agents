import OMAStatements.S_mo_120520

open OMA.S_mo_120520



theorem OMA.solution : type_of% @OMA.S_mo_120520.main := by
  classical
  intro V T G tree Y
  constructor
  · rintro ⟨hv, he⟩
    let pick (S : Set T) (h : S.Nonempty) : T := Classical.choose h
    let F : Face V G → Set T := fun a => match a with
      | .vert v => Y v
      | .edge u v h => {pick (Y u ∩ Y v) (he u v h)}
    refine ⟨F, fun _ => rfl, ?_, ?_, ?_⟩
    · intro a
      cases a with
      | vert v => exact hv v
      | edge u v h =>
        refine ⟨Set.singleton_nonempty _, fun a b => ?_⟩
        have h1 : a.val = pick _ (he u v h) := a.property
        have h2 : b.val = pick _ (he u v h) := b.property
        exact (Subtype.ext (h1.trans h2.symm)) ▸ SimpleGraph.Reachable.rfl
    · intro v a h
      cases a with
      | vert u => have : v = u := h; subst v; exact Set.Subset.rfl
      | edge u z hz =>
        have hm : pick _ (he u z hz) ∈ Y u ∩ Y z := Classical.choose_spec (he u z hz)
        rcases (show v = u ∨ v = z from h) with rfl | rfl
        · exact Set.singleton_subset_iff.mpr hm.1
        · exact Set.singleton_subset_iff.mpr hm.2
    · intro u v h
      change {pick (Y u ∩ Y v) _} = {pick (Y v ∩ Y u) _}
      simp only [Set.inter_comm (Y u) (Y v)]
  · rintro ⟨F, hv, hs, inc, _⟩
    refine ⟨fun v => hv v ▸ hs (.vert v), ?_⟩
    intro u v h
    obtain ⟨a, ha⟩ := (hs (.edge u v h)).1
    exact ⟨a, hv u ▸ inc u (.edge u v h) (by simp [support]) ha,
      hv v ▸ inc v (.edge u v h) (by simp [support]) ha⟩
