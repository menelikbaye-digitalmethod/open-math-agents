import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hq4 : q ^ 4 - q ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have hq2' : q ^ 2 + 1 ≠ 0 := by positivity
  have hq6 : q ^ 6 + 1 ≠ 0 := by positivity
  have hq4' : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
  have hA : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  have hk : ∀ k : ℕ, q ^ k - (q ^ k)⁻¹ = (q ^ (2 * k) - 1) / q ^ k := by
    intro k; field_simp; ring
  simp only [qint, hA, hk]
  have e4 : q ^ (2 * 2) - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
  have e6 : q ^ (2 * 3) - 1 = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) := by ring
  have e12 : q ^ (2 * 6) - 1 = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) * (q ^ 2 + 1) * (q ^ 4 - q ^ 2 + 1) := by ring
  rw [e4, e6, e12]
  have h5 : (1 - q ^ 2 + q ^ 4) = q ^ 4 - q ^ 2 + 1 := by ring
  rw [h5]
  field_simp
