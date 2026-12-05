import Mathlib

/-!
# A262750: least z with n - phi(z^2) a sum of two squares x^2 + y^2, x*y*z even

Source: https://oeis.org/A262750
Credit: @PieLord757

Name: Least positive integer z such that n - phi(z^2) = x^2 + y^2 for some integers x and y with
x*y*z even and phi(k^2) < n for all 0 < k < z, or 0 if no such z exists, where phi(.) is Euler's
totient function. Offset 1.

Zhi-Wei Sun (2015), in the comments:
  Conjecture: a(n) <= sqrt(n) except for n = 3, 8, 13, 32.

Conventions:
* a(n) is `sInf` of the set of admissible z (so it is 0 when no z exists, as in the name).
* The subtraction n - phi(z^2) is taken in ℤ.
* a(n) <= sqrt(n) is a(n)^2 <= n. "except for n = 3, 8, 13, 32" is stated as an equivalence
  over n ≥ 1: the bound holds exactly for the n not in {3, 8, 13, 32} (at those four n the data
  gives a(n) = 2, 4, 4, 6 > sqrt(n)).
-/

namespace OMA.S_oeis_a262750

/-- A262750(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {z : ℕ | 0 < z ∧
    (∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧ Even (x * y * z)) ∧
    ∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n}

/-- Sun's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n ^ 2 ≤ n ↔ n ∉ ({3, 8, 13, 32} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a262750
