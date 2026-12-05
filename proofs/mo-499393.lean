import OMAStatements.S_mo_499393
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_499393.main := by
  intro G Q hQ f hf
  let η := Q.fromSpecStalk (genericPoint Q)
  change (∃ s : Q ⤏ G, s.compHom f = (𝟙 Q : Q ⟶ Q).toRationalMap) ↔
    ∃ p : Spec Q.functionField ⟶ pullback f η, p ≫ pullback.snd f η = 𝟙 _
  let e := Scheme.RationalMap.equivFunctionField (𝟙 Q) f
  constructor
  · rintro ⟨s, hs⟩
    let x := e.symm ⟨s, hs⟩
    have hx : x.val ≫ f = η := by simpa [η] using x.property
    have w : x.val ≫ f = (𝟙 (Spec Q.functionField)) ≫ η := by simpa only [Category.id_comp] using hx
    exact ⟨pullback.lift x.val (𝟙 _) w, pullback.lift_snd _ _ _⟩
  · rintro ⟨p, hp⟩
    have hw : (p ≫ pullback.fst f η) ≫ f = η := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hp, Category.id_comp]
    let s := e ⟨p ≫ pullback.fst f η, by simpa [η] using hw⟩
    exact ⟨s.val, s.property⟩
