import OMAStatements.S_mo_252659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252659.main := by
  rintro ⟨f, hn, hi⟩
  have hn' := hn none
  have hi' := hi none
  cases h : f none with
  | none =>
      simp [h, OMA.S_mo_252659.invSphere] at hi'
  | some z =>
      have hz : z = -z := by
        simpa [h, OMA.S_mo_252659.negSphere] using hn'
      have hz0 : z = 0 := by linear_combination (1/2 : ℂ) * hz
      simp [h, hz0, OMA.S_mo_252659.invSphere] at hi'
