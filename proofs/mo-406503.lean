import OMAStatements.S_mo_406503
import Mathlib

open CategoryTheory OMA.S_mo_406503

theorem OMA.solution : type_of% @OMA.S_mo_406503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C inst
    refine ⟨⟨inferInstance⟩, ?_⟩
    intro X Y f g
    constructor
    · constructor
      · rintro ⟨η⟩
        exact LocallyDiscrete.eq_of_hom η
      · intro h
        subst g
        exact ⟨𝟙 f⟩
    · infer_instance
  · refine ⟨⟨inferInstance⟩, ?_⟩
    intro X Y f g
    constructor
    · rintro ⟨η⟩
      exact Discrete.eq_of_hom η
    · intro h
      subst g
      exact ⟨𝟙 (Discrete.mk f)⟩
  · intro C _ _ A B D E f f' g g' hf hg
    obtain ⟨α⟩ := hf
    obtain ⟨β⟩ := hg
    have h₁ := Discrete.eq_of_hom α
    have h₂ := Discrete.eq_of_hom β
    change f = f' at h₁
    change g = g' at h₂
    subst f'
    subst g'
    exact ⟨𝟙 _⟩
  · intro A B C D _ _ _ _
    constructor
    · intro F G H I α β
      exact ⟨NatTrans.hcomp α β⟩
    · intro F G H I α β
      exact ⟨NatTrans.prod α β⟩
  · intro J C _ _ j X Y f g h
    exact congrArg (fun α => α.app j) h
