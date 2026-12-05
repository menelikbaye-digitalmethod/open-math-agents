import OMAReductions.R_oeis_a000276_R1
import Mathlib

/-!
# First Mathar recurrence for OEIS A000276

We prove `OMA.R_oeis_a000276_R1.H1`: for every `n ≥ 6`,
`(-(n : ℚ) + 2) * a n + ((n : ℚ) - 1) * (2 * (n : ℚ) - 5) * a (n - 1) -
  ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * a (n - 2) = 0`,
where `a n = ((n - 1)! : ℚ) * (harmonic (n - 2) - 1)`.

Writing `n = m + 4` and expanding `(m + 3)!`, `(m + 2)!`, `harmonic (m + 2)`, and `harmonic (m + 1)`
in terms of `(m + 1)!` and `harmonic m` reduces the identity to a rational-function identity closed
by `field_simp; ring`.
-/

open OMA.S_oeis_a000276

theorem OMA.solution : OMA.R_oeis_a000276_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : m + 4 - 1 = m + 3 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h3 : m + 3 - 1 = m + 2 := by omega
  have h4 : m + 3 - 2 = m + 1 := by omega
  have h5 : m + 2 - 1 = m + 1 := by omega
  have h6 : m + 2 - 2 = m := by omega
  simp only [a, h1, h2, h3, h4, h5, h6]
  have hf3 : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ,
      show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hf2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hh2 : harmonic (m + 2) = harmonic m + ((m : ℚ) + 1)⁻¹ + ((m : ℚ) + 2)⁻¹ := by
    rw [show m + 2 = (m + 1) + 1 by omega, harmonic_succ, harmonic_succ]
    push_cast
    ring
  have hh1 : harmonic (m + 1) = harmonic m + ((m : ℚ) + 1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    ring
  rw [hf3, hf2, hh2, hh1]
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hm1, hm2]
  ring
