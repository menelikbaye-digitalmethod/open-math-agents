import OMAStatements.S_oeis_a104722
import Mathlib

open Finset OMA.S_oeis_a104722

lemma P (f : ℕ → ℤ) n : ∑ i ∈ range (2*n+1+1), f i = ∑ i ∈ range (n+1), (f (2*i) + f (2*i+1)) := by
  induction n <;> simp_all [mul_add, sum_range_succ, add_assoc]

lemma S n : ∑ i ∈ range (n+1), (catalan i : ℤ) * catalan (n-i) = catalan (n+1) := by
  simp [catalan_succ, sum_range]

lemma R (n : ℕ) : ((n:ℤ)+2) * catalan (n+1) = (4*n+2) * catalan n := by
  have := Nat.succ_mul_centralBinom_succ n
  zify [← succ_mul_catalan_eq_centralBinom] at this
  exact mul_left_cancel₀ n.cast_add_one_ne_zero (by linarith)

lemma U n : a (n+1) = catalan ((n+1)/2+1) + catalan (n/2+1) := by
  have := S (n/2+1)
  rw [sum_range_succ] at this
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' n <;> rw [a, h] <;> [skip; rw [sum_range_succ]] <;>
  rw [P, sum_congr rfl fun i _ =>
    (?_ : _ = (catalan i:ℤ) * catalan ((n+1)/2-i) + catalan i * catalan (m-i)), sum_add_distrib]
  all_goals simp [b, Nat.mul_add_div, h, S, add_assoc] at * <;> first | linarith | congr <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a104722.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := R (k/2+1)
  have := R (k/2+2)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k <;> simp [U, Nat.mul_add_div, add_assoc] at * <;> linarith
