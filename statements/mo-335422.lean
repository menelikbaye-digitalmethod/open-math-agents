import Mathlib

/-!
# MathOverflow 335422: the complement of the numbers of the form 4mn - m - n

Source: https://mathoverflow.net/questions/335422 (CC BY-SA).

Question: numbers of the form 4mn - m - n with m, n positive integers form
A = {2, 5, 8, 11, 12, 14, 17, 19, 20, 23, 26, ...}; their complement in the positive integers is
B = {1, 3, 4, 6, 7, 9, 10, 13, 15, 16, 18, ...}. Is it possible to write the set B with some
polynomial in one or more variables, like the set A?

The answer posted on MathOverflow characterises the two sets: k is in A exactly when 4k + 1 has a
prime divisor of the form 4l + 3, so k is in B exactly when every prime divisor of 4k + 1 is of the
form 4l + 1.

Formalization notes:
* `A` is the set of natural numbers k with k = 4mn - m - n for some positive integers m, n (written
  without subtraction as k + m + n = 4mn), and `B` is the set of positive integers not in `A`.
* "B can be written with a polynomial" is formalised in the standard sense of Diophantine
  representation: there are a number of variables `m` and a polynomial `Q` with integer
  coefficients in `m` variables such that B is exactly the set of positive values of `Q` at
  arguments that are natural numbers. (The set A is likewise a set of values of the polynomial
  4mn - m - n, all of which are positive.)
* `main` states this together with the characterisation of B from the answer.
-/

namespace OMA.S_mo_335422

/-- The numbers of the form 4mn - m - n with m, n positive integers. -/
def A : Set ℕ := {k | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ k + m + n = 4 * m * n}

/-- The positive integers that are not of the form 4mn - m - n. -/
def B : Set ℕ := {k | 0 < k ∧ k ∉ A}

/-- B is the set of positive values of an integer polynomial at natural-number arguments, and B
consists of the positive k for which every prime divisor of 4k + 1 is congruent to 1 mod 4. -/
theorem main :
    (∃ (m : ℕ) (Q : MvPolynomial (Fin m) ℤ), ∀ k : ℕ,
      k ∈ B ↔ 0 < k ∧ ∃ v : Fin m → ℕ, MvPolynomial.eval (fun i => (v i : ℤ)) Q = (k : ℤ)) ∧
    ∀ k : ℕ, k ∈ B ↔ 0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ 4 * k + 1 → p % 4 = 1 := by
  sorry

end OMA.S_mo_335422
