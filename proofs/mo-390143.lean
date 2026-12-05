import OMAStatements.S_mo_390143
import Mathlib
open OMA.S_mo_390143
theorem OMA.solution : type_of% @OMA.S_mo_390143.main := by
  rintro ⟨K, ⟨g, hg⟩, hK⟩
  have h1 := hK H₁ ⟨1, .inr (by simp)⟩ hg
  have h2 := hK H₂ ⟨Equiv.swap 1 2, .inr (by decide)⟩ hg
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | (simp [mul_inv_eq_one] at h1; exact absurd h1 (by decide)) | (simp [mul_inv_eq_one] at h2; exact absurd h2 (by decide)) | exact absurd (h1.symm.trans h2) (by decide)
