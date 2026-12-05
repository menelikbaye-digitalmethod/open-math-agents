import OMAStatements.S_mo_460310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460310.main := by
  intro B T A U V C _ _ _ _ _ _ incl proj k₀ forget k₁ h₁ h₂ h₃
  classical
  let N := (k₁.comp incl).range
  have liftEx (x : k₀.ker) : ∃ t, proj t = x.val := (h₂ _).mp x.property
  choose lift hl using liftEx
  have equivLift (s t : T) (h : proj s = proj t) :
      (↑(k₁ s) : C ⧸ N) = ↑(k₁ t) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    obtain ⟨b, hb⟩ := (h₁ (s-t)).mp (by simp [map_sub, h])
    exact ⟨b, by change k₁ (incl b) = _; rw [hb, map_sub]⟩
  let d : k₀.ker →+ C ⧸ N := {
    toFun := fun x => ↑(k₁ (lift x))
    map_zero' := by simpa using equivLift (lift 0) 0 (by simp [hl])
    map_add' := fun x y => by
      simpa using equivLift (lift (x+y)) (lift x + lift y) (by simp [hl]) }
  have graph (x : k₀.ker) (c : C) :
      d x = (c : C ⧸ N) ↔ ∃ t, proj t = x.val ∧ k₁ t = c := by
    constructor
    · intro h
      obtain ⟨b,hb⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
      change k₁ (incl b) = k₁ (lift x) - c at hb
      refine ⟨lift x - incl b, ?_, ?_⟩
      · rw [map_sub, hl, (h₁ _).mpr ⟨b,rfl⟩, sub_zero]
      · rw [map_sub, hb]; abel
    · rintro ⟨t, ht, rfl⟩
      exact equivLift _ _ ((hl x).trans ht.symm)
  refine ⟨d, ⟨graph, ?_⟩, ?_⟩
  · intro x
    simpa using (graph x 0).trans (show
      (∃ t, proj t = x.val ∧ k₁ t = 0) ↔
        ∃ v, proj (forget v) = x.val from by
      constructor
      · rintro ⟨t,ht,ht'⟩
        obtain ⟨v,rfl⟩ := (h₃ _).mp ht'
        exact ⟨v,ht⟩
      · rintro ⟨v,hv⟩
        exact ⟨_,hv,(h₃ _).mpr ⟨v,rfl⟩⟩)
  · intro d' hd'
    exact DFunLike.ext _ _ fun x => (hd'.1 x _).mpr ⟨_,hl x,rfl⟩
