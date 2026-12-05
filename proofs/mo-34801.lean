import OMAStatements.S_mo_34801

open OMA.S_mo_34801

theorem OMA.solution : type_of% @OMA.S_mo_34801.main := by
  intro F _ _ u σ
  apply Quotient.sound
  change (Complex.log (σ ((u : NumberField.RingOfIntegers F) : F))).re =
    ((Real.log ‖σ ((u : NumberField.RingOfIntegers F) : F)‖ : ℝ) : ℂ).re
  rw [Complex.log_re, Complex.ofReal_re]
