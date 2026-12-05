import Mathlib

/-!
# A349093: a(n) is the smallest nonprime number m (m = A018252(t)) such that n divides the product P(t) of all nonprime numbers up to and including m (P(t) = A036691(t-1)).

Source: https://oeis.org/A349093
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A349093 (Lechoslaw Ratajczak, Mar 25 2022): Conjecture:
the equation a(n) = a(n+1) has no solutions.

Conventions:
* The sequence has offset 1 (data 1, 4, 6, 4, 10, 6, 14, 6, 9, 10, 22, 6, ...).
* The nonprime numbers (A018252) are the positive integers that are not prime (1 included). P m is
  the product of all nonprime k with 1 <= k <= m. a(n) is the least nonprime m with n | P m; the
  conjecture is stated as: no m is simultaneously the least such for n and for n + 1 (`IsLeast`),
  for every n >= 1 (the offset).
-/

namespace OMA.S_oeis_a349093

/-- The product of all nonprime numbers k with 1 <= k <= m. -/
def P (m : ℕ) : ℕ := ∏ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ k.Prime), k

/-- The set whose least element is a(n). -/
def S (n : ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ ¬ m.Prime ∧ n ∣ P m}

/-- The conjecture recorded in A349093. -/
theorem main : ∀ n m : ℕ, 1 ≤ n → IsLeast (S n) m → ¬ IsLeast (S (n + 1)) m := by
  sorry

end OMA.S_oeis_a349093
