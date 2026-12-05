import OMAStatements.S_mo_136103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136103.main := by
  intro K _ V W _ _ _ _ _ _ Q R e h
  let C : Set V := {v : V | ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ Q}
  let D : Set W := {w : W | ∃ hw : w ≠ 0, Projectivization.mk K w hw ∈ R}
  let f := Projectivization.map (e : V →ₗ[K] W) e.injective
  have hf : Function.Injective f := Projectivization.map_injective _ _
  have hm (v : V) (hv : v ≠ 0) : f (Projectivization.mk K v hv) =
      Projectivization.mk K (e v) (e.map_ne_zero_iff.mpr hv) :=
    Projectivization.map_mk _ _ _ _
  have hCD : (e : V → W) '' C = D := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    constructor
    · rintro ⟨u, ⟨hu, hq⟩, huv⟩
      obtain rfl := e.injective huv
      refine ⟨e.map_ne_zero_iff.mpr hu, ?_⟩
      rw [← hm u hu, ← h]
      exact ⟨_, hq, rfl⟩
    · rintro ⟨hw, hr⟩
      have hv := e.map_ne_zero_iff.mp hw
      rw [← hm v hv, ← h] at hr
      obtain ⟨p, hp, heq⟩ := hr
      exact ⟨v, ⟨hv, hf heq ▸ hp⟩, rfl⟩
  have hspan : Submodule.map (e : V →ₗ[K] W) (Submodule.span K C) =
      Submodule.span K D := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span K) hCD
  exact ((e.submoduleMap (Submodule.span K C)).trans
    (LinearEquiv.ofEq _ _ hspan)).finrank_eq
