import Mathlib

/-!
# Minesweeper as a linear algebra problem

Source: https://mathoverflow.net/questions/377343
Credit: @zarnab222-dev

The source reduces a 0/1 linear system to reduced row echelon form and applies to each row
c_1 x_1 + ... + c_n x_n = r the rules: if the total (RHS) is not zero and is the same as the sum
of the positive (or negative) numbers in the row then they must all be 1s; if the total is zero
and there are only positive (or negative) numbers then they must all be zeros.
Stated here for rational coefficients and variables taking values 0 or 1: (1) if r equals the
sum of the positive coefficients, every variable with positive coefficient is 1 (and every one
with negative coefficient is 0); (2) the same with negative in place of positive; (3) if r = 0
and all coefficients are nonnegative, every variable with positive coefficient is 0; (4) the
same with nonpositive coefficients and negative in place of positive. The
hypothesis that r is nonzero in rules (1) and (2) is not needed and is dropped.
-/

namespace OMA.S_mo_377343

theorem main : ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ),
    (∀ i, x i = 0 ∨ x i = 1) → ∑ i, c i * x i = r →
    (r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i →
      (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0)) ∧
    (r = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i →
      (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0)) ∧
    (r = 0 → (∀ i, 0 ≤ c i) → ∀ i, 0 < c i → x i = 0) ∧
    (r = 0 → (∀ i, c i ≤ 0) → ∀ i, c i < 0 → x i = 0) := by
  sorry

end OMA.S_mo_377343
