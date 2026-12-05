import OMAStatements.S_oeis_a184674
import Mathlib

open OMA.S_oeis_a184674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main := by
  intro n hn
  have s (x : ℚ) (hx : 2 ≤ x) : x^2/4 - 1/2 < (x/2 - 1/(2*x))^2 ∧ (x/2 - 1/(2*x))^2 < x^2/4 - 1/4 := by
    have h0 : 0 < x := by linarith
    have e : (x/2 - 1/(2*x))^2 = x^2/4 - 1/2 + 1/(4*x^2) := by
      field_simp
      ring
    have : 1/(4*x^2) < 1/4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [e]
    constructor <;> linarith [show 0 < 1/(4*x^2) by positivity]
  have k (y : ℚ) (v : ℤ) (h1 : (v:ℚ) ≤ y) (h2 : y < v + 1) : ⌊y⌋ = v := Int.floor_eq_iff.2 ⟨h1, h2⟩
  have hj (j : ℕ) : (0:ℚ) ≤ j := j.cast_nonneg
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2*j+2 ∨ n = 2*j+3 := ⟨(n-2)/2, by omega⟩
  · obtain ⟨h1, h2⟩ := s (2*j+2) (by linarith [hj j])
    rw [a, b, show 2*j+2-1 = 2*j+1 from rfl, k _ ((j:ℤ)^2+2*j) ?_ ?_, k _ ((j:ℤ)^2+4*j+2) ?_ ?_] <;> push_cast <;> linarith
  · obtain ⟨h1, h2⟩ := s (2*j+3) (by linarith [hj j])
    rw [a, b, show 2*j+3-1 = 2*j+2 from rfl, k _ ((j:ℤ)^2+3*j+1) ?_ ?_, k _ ((j:ℤ)^2+5*j+4) ?_ ?_] <;> push_cast <;> linarith
