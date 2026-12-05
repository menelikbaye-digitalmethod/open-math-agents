import OMAStatements.S_mo_325526
import Mathlib
open OMA.S_mo_325526
theorem OMA.solution : type_of% @OMA.S_mo_325526.main := by
  intro H G X V _ _ _ _ _ P ρ i s hs
  let p (g : G) (x : X) : P := ⟨_, hs g x⟩
  have frame (g : G) (x : X) : i g * s x = s (g • x) * (p g x).val := by simp [p, mul_assoc]
  have rel (g : G) (x : X) (u v : V) : Same P ρ (i g * s x) u (s (g • x)) v ↔ v = ρ (p g x) u := by
    constructor
    · rintro ⟨q,h,e⟩
      have eq : q = p g x := Subtype.ext (mul_left_cancel (h.symm.trans (frame g x)))
      simpa [eq] using e
    · intro h
      exact ⟨_, frame g x,h⟩
  refine ⟨fun g x => ρ (p g x), fun _ _ => rfl, rel, ?_, ?_⟩
  · intro g h x
    rw [← map_mul]
    apply congrArg ρ
    apply Subtype.ext
    simp [p, mul_smul, mul_assoc]
  · intro f
    simp_rw [rel]
