import Mathlib

/-!
# Rational functions over Q with rational critical points

Source: https://mathoverflow.net/questions/486998
Credit: @max-otc

Claim (the expected answer to the question): for every n ≥ 1 there is a rational function g/h over Q
in lowest terms, of degree n = max (deg g) (deg h), such that the numerator g'h - g h' of the
derivative is a separable polynomial of degree 2n-2 that splits completely over Q.
Conventions: n ≥ 1 (for n = 0 the degree 2n-2 is meaningless). Coprimality of g and h encodes lowest
terms. Splitting over Q is expressed as: the number of roots in Q, counted with multiplicity,
equals the degree.
Not stated here: the optional wish that the critical points map to pairwise distinct values.
-/

namespace OMA.S_mo_486998

open Polynomial

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ g h : ℚ[X], IsCoprime g h ∧ h ≠ 0 ∧
    max g.natDegree h.natDegree = n ∧
    (derivative g * h - g * derivative h).natDegree = 2 * n - 2 ∧
    (derivative g * h - g * derivative h).Separable ∧
    (derivative g * h - g * derivative h).roots.card =
      (derivative g * h - g * derivative h).natDegree := by
  sorry

end OMA.S_mo_486998
