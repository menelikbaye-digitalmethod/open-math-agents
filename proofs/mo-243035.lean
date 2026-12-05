import OMAStatements.S_mo_243035
import Mathlib
open OMA.S_mo_243035

theorem OMA.solution : type_of% @OMA.S_mo_243035.main := by
  intro n p q r hr
  have calcSym (u : Forms n) (a b : Bool) (I J : Finset (Fin n)) : symbol r u a b I J = (r : ℂ)^4 * u a b I J := by
    cases a <;> cases b <;> simp [symbol, hol, anti, holAdj, antiAdj] <;> ring
  have h : (r : ℂ)^4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  constructor
  · intro u hu a b I J hab
    rw [calcSym, hu a b I J hab, mul_zero]
  · intro v hv
    let inv : Forms n := fun a b I J => v a b I J / (r : ℂ)^4
    refine ⟨inv, ⟨?_, ?_⟩, ?_⟩
    · intro a b I J hab
      simp [inv, hv a b I J hab]
    · funext a b I J
      rw [calcSym, mul_comm]
      exact div_mul_cancel₀ _ h
    · intro u hu
      funext a b I J
      apply (eq_div_iff h).2
      rw [mul_comm, ← calcSym, hu.2]
