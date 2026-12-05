import Mathlib

/-!
# A generalization of Bernoulli's inequality

Source: https://mathoverflow.net/questions/306341

Formalisation notes.
The question states: if a_1 >= a_2 >= ... >= a_n >= 1, or
0 <= a_1 <= a_2 <= ... <= a_n <= 1, and alpha_1 >= alpha_2 >= ... >= alpha_n >= 1,
then (sum_i alpha_i) (sum_i a_i^alpha_i) >= sum_i alpha_i (sum_j a_i^alpha_j).
The a_i and alpha_i are taken to be real numbers (indexed by Fin n), and the
powers are real powers (Real.rpow; all bases are nonnegative here). The two
monotonicity hypotheses are expressed with Antitone and Monotone on Fin n.
We formalise only the inequality. The question also asserts a characterisation
of the equality case and asks for applications; both are left out.
-/

namespace OMA.S_mo_306341

open Finset

theorem main : ∀ (n : ℕ) (a α : Fin n → ℝ),
    Antitone α → (∀ i, 1 ≤ α i) →
    ((Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1)) →
    ∑ i, α i * (∑ j, a i ^ α j) ≤ (∑ i, α i) * (∑ i, a i ^ α i) := by
  sorry

end OMA.S_mo_306341
