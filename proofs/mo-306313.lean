import OMAStatements.S_mo_306313
import Mathlib
open OMA.S_mo_306313

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306313.main) := by
  intro h
  obtain ⟨s,A,B,hs,hrel,⟨u,hu⟩,⟨v,hv⟩⟩ := h x 0 (by simp [mul_comm])
  have he : x*y*(s+y*u+x*v)=0 := by linear_combination hrel - y*hu - x*hv
  have hz := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
  apply hs
  simpa [x,y] using congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0:ℂ))) hz
