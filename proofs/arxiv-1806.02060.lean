import OMAStatements.S_arxiv_1806_02060
import Mathlib

open Polynomial in
theorem OMA.aux : ∀ k j : ℕ,
    (OMA.S_arxiv_1806_02060.rising (k+1)).coeff j ≤ 2 ^ k * (k+1).factorial := by
  intro k
  induction k with
  | zero =>
    intro j
    simp only [OMA.S_arxiv_1806_02060.rising, one_mul]
    rcases j with _ | _ | j
    · simp
    · simp [coeff_X, coeff_one]
    · simp [coeff_X, coeff_one]
  | succ k ih =>
    intro j
    have hB : ∀ i, (OMA.S_arxiv_1806_02060.rising (k+1)).coeff i ≤ 2 ^ k * (k+1).factorial := ih
    have hf : (k+2).factorial = (k+2) * (k+1).factorial := Nat.factorial_succ (k+1)
    have hx : (OMA.S_arxiv_1806_02060.rising (k+1) * X).coeff j ≤ 2 ^ k * (k+1).factorial := by
      rcases j with _ | j
      · simp
      · rw [coeff_mul_X]; exact hB j
    rw [show k + 1 + 1 = (k+1) + 1 from rfl, OMA.S_arxiv_1806_02060.rising, mul_add, coeff_add,
      coeff_mul_C, hf, pow_succ]
    have h2 := hB j
    nlinarith [Nat.zero_le (2 ^ k * (k+1).factorial)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02060.main := by
  intro m hm j
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using OMA.aux k j
