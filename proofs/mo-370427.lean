import OMAStatements.S_mo_370427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    rw [hg, Polynomial.mul_coeff_zero]
    simp
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
