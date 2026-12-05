import Mathlib

/-!
# A289329: Triangle of coefficients of the Nim counting polynomials p_n(x)

Source: https://oeis.org/A289329
Author of the entry: Jane Wang, Jul 02 2017.

Name: "Triangle of coefficients of polynomials p_n(x) (exponents in increasing order) where
2^(x-n-1)p_n(x)/n! counts the ways a game of Nim with two piles of sizes x and n can be
played out (x > 0, n >= 0)."

Conjecture (from the entry): "The coefficients are conjectured to be positive integers."

Formalization notes.
* `nim x n` is the number of ways to play out a Nim game starting from the ordered pair of
  piles (x, n): a play is a sequence of moves, each removing at least one token from one pile,
  ending at (0, 0). From (0, 0) there is exactly one (empty) play; otherwise the first move goes
  to (i, n) with i < x or to (x, j) with j < n. This agrees with the 14 plays listed in the
  entry for (2, 2).
* Row n of the triangle is the list of coefficients of p_n, of degree n (row n has n+1 terms,
  offset 0). The defining relation, multiplied out to avoid the negative power of 2, is
  2^x * p_n(x) = 2^(n+1) * n! * nim x n for every integer x > 0. A polynomial is determined by
  its values at infinitely many points, so p_n is unique, and the conjecture says exactly that
  p_n has integer coefficients and that its coefficients of x^0, ..., x^n are all positive.
* So the statement is: for every n there is an integer polynomial p of degree n, with positive
  coefficients in degrees 0..n, satisfying the defining relation.
-/

namespace OMA.S_oeis_a289329

/-- Number of ways to play out Nim from the ordered piles (x, n) down to (0, 0). -/
def nim : ℕ → ℕ → ℕ
  | x, n => if x = 0 ∧ n = 0 then 1 else (∑ i : Fin x, nim i n) + ∑ j : Fin n, nim x j
termination_by x n => x + n
decreasing_by
  all_goals simp_wf

theorem main : ∀ n : ℕ, ∃ p : Polynomial ℤ, p.natDegree = n ∧ (∀ k ≤ n, 0 < p.coeff k) ∧
    ∀ x : ℕ, 0 < x →
      (2 : ℚ) ^ x * ((p.eval (x : ℤ) : ℤ) : ℚ) = 2 ^ (n + 1) * (n.factorial : ℚ) * (nim x n : ℚ) := by
  sorry

end OMA.S_oeis_a289329
