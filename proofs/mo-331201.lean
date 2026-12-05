import OMAStatements.S_mo_331201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331201.main := by
  intro G A _ _ i P B K j hj iw X χ normχ rat H height pairing x
  have invH (p : P) (a : A) : H (i p * a) = H a := by
    obtain ⟨b,k,rfl⟩ := iw a
    rw [← hj p, ← mul_assoc]
    change H (((j p * b : B) : A) * k) = _
    funext c
    rw [height, height, map_mul, rat, NumberField.prod_abs_eq_one (Units.ne_zero (χ c p)), one_mul]
  let f := fun g : G => Real.exp (pairing (H (i g * x)))
  have eqf (a b : G) (h : (QuotientGroup.rightRel P).r a b) : f a = f b := by
    let p : P := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
    have hb : b = (p : G) * a := by simp [p]
    unfold f
    rw [hb, map_mul, mul_assoc, invH]
  refine ⟨Quotient.lift f eqf, fun _ => rfl, ?_⟩
  intro F hF
  funext q
  exact Quotient.inductionOn q hF
