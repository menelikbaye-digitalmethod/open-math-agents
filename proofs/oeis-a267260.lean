import OMAStatements.S_oeis_a267260
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a267260 PowerSeries Finset

lemma P (t : ℕ) : ∀ i : ℤ, cell 111 t i ↔ t % 2 = 0 ∧ 0 ≤ i ∧ (i = t - 6 ∨ t - 4 ≤ i ∧ i ≤ t) ∨
    t % 2 = 1 ∧ (i < 1 ∨ i < t - 4 ∨ i = t - 1 ∨ t < i) := by
  induction t <;> intro i <;> simp [cell, show ∀ l c r, ruleOut 111 l c r ↔ ¬l ∨ (c ↔ ¬r)
    by decide, *] <;> omega

lemma A (t : ℕ) (h : 5 ≤ t) : (onCount 111 t : ℤ) = ite (t % 2 = 0) 6 (2 * t - 3 : ℤ) := by
  have e : ∀ j : ℕ, ite (cell 111 t (j - t)) (1 : ℤ) 0 =
      ite (t % 2 = 0) (ite (j = 2 * t - 6) 1 0 + ite (j = 2 * t - 1) 1 0) 1 +
      ite (t % 2 = 0) 1 (-1) * (ite (j = 2 * t - 4) 1 0 + ite (j = 2 * t - 3) 1 0 +
      ite (j = 2 * t - 2) 1 0 + ite (j = 2 * t) 1 0) := fun j => by grind [P]
  simp [onCount, e, sum_add_distrib, -sum_boole]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a267260.main := by
  have V : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 11 ∧ a 4 = 16 := by decide
  refine have F := ?_; ⟨F, ?_⟩
  · intro n h
    induction n, h using Nat.le_induction with
    | base => norm_num [V]
    | succ n h ih =>
      rw [a, sum_range_succ, ← a, A _ (by omega)]
      push_cast
      grind [neg_one_pow_eq_ite]
  · ext n
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
      simp [F, V, pow_succ, ← mul_assoc, mul_sub, mul_add, sub_mul, add_mul, two_mul, coeff_X] <;>
      ring
