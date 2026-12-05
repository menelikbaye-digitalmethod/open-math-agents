import OMAStatements.S_oeis_a098664
import Mathlib

/-!
Shorter proof by Riccardo Trezzi with OpenAI Codex, based on ivillar's
accepted parity and factorial proof. A common normalization closes both
parity cases after rewriting the four adjacent indices.
-/

open OMA.S_oeis_a098664

lemma even_value (m : ℕ) :
    a (2*m) = (4 : ℚ)^m * ((2*m).factorial : ℚ) / (m.factorial : ℚ)^2 := by
  have he := even_two_mul m
  have ho := Nat.not_odd_iff_even.mpr he
  simp only [a, i0, i1, if_pos he, if_neg ho, show 2*m/2=m by omega, pow_mul]
  norm_num
  ring

lemma odd_value (m : ℕ) :
    a (2*m+1) = (4 : ℚ)^m * ((2*m+1).factorial : ℚ) /
      ((m.factorial : ℚ) * ((m+1).factorial : ℚ)) := by
  have ho := odd_two_mul_add_one m
  have he := Nat.not_even_iff_odd.mpr ho
  simp only [a, i0, i1, if_neg he, if_pos ho, show (2*m+1-1)/2=m by omega,
    show (2*m+1+1)/2=m+1 by omega, pow_succ, pow_mul]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a098664.main := by
  intro n hn
  let k := (n-3)/2
  have h : n=2*k+3 ∨ n=2*k+4 := by dsimp [k]; omega
  rcases h with h | h
  all_goals first
  | rw [h, show 2*k+3=2*(k+1)+1 by ring,
      show 2*(k+1)+1-1=2*(k+1) by omega,
      show 2*(k+1)+1-2=2*k+1 by omega,
      show 2*(k+1)+1-3=2*k by omega,
      odd_value, even_value, odd_value, even_value]
  | rw [h, show 2*k+4=2*(k+2) by ring,
      show 2*(k+2)-1=2*(k+1)+1 by omega,
      show 2*(k+2)-2=2*(k+1) by omega,
      show 2*(k+2)-3=2*k+1 by omega,
      even_value, odd_value, even_value, odd_value]
  all_goals
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    norm_num [Nat.mul_add, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
