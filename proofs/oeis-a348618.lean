import OMAStatements.S_oeis_a348618
import Mathlib

open OMA.S_oeis_a348618 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348618.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  have : 3*(2*i+3)-1 = 6*i+8 ∧ (6*i+8)/2 = 3*i+4 ∧ 3*(2*i+1)-1 = 6*i+2 ∧ (6*i+2)/2 = 3*i+1 ∧ 3*i+4-(2*i+3) = i+1 ∧ 6*i+8-(3*i+4) = 3*i+4 ∧ 2*i+2-(i+1) = i+1 ∧ 3*i+1-(2*i+1) = i ∧ 6*i+2-(3*i+1) = 3*i+1 ∧ 2*i-i = i ∧ 3*(2*i+4)/2-1 = 3*i+5 ∧ 3*(2*i+2)/2-1 = 3*i+2 ∧ 3*i+5-(2*i+4) = i+1 ∧ 3*i+2-(2*i+2) = i := (by omega)
  <;> simp (disch := omega) [a, pow_add, pow_mul, Nat.cast_choose, Nat.factorial, this] <;> field_simp <;> ring
