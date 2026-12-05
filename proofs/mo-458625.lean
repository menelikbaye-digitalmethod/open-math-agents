import OMAStatements.S_mo_458625
import Mathlib
open OMA.S_mo_458625
private lemma nz (a : Sphere) : a.val ≠ 0 := by
  intro h
  have t := a.property
  rw [h, map_zero] at t
  exact zero_ne_one t
private lemma cancelMid (a b c : Sphere) (v : H) : rot a b v * rot b c 1 = rot a c v := by
  simp only [rot, mul_one]
  simp [← mul_assoc, inv_mul_cancel_right₀ (nz b)]
private noncomputable def negS (a : Sphere) : Sphere := ⟨-a.val, by simpa using a.property⟩
theorem OMA.solution : type_of% @OMA.S_mo_458625.main := by
  intro x y u z K h
  constructor
  · rintro ⟨a,b,c,hf,hg,rfl⟩ v
    rw [hf,hg,cancelMid]
  · intro hk
    rcases h with h|h
    · have he : y = u := Subtype.ext h
      subst u
      exact ⟨x,y,z,rfl,rfl,funext fun v => (hk v).trans (cancelMid x y z v)⟩
    · have he : rot u z = rot y (negS z) := by
        funext v
        simp [rot, negS, h]
      refine ⟨x,y,negS z,rfl,he,funext fun v => ?_⟩
      rw [hk, he, cancelMid]
