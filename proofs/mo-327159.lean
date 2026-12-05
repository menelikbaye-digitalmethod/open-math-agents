import OMAStatements.S_mo_327159
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327159.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, pow_two]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
