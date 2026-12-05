import Mathlib

/-!
# A285022: Numbers n such that A002088(n) < 3n^2/Pi^2

Source: https://oeis.org/A285022
Author of the entry: Amiram Eldar, Apr 08 2017.

Conjecture (quoted in the entry): "James Joseph Sylvester conjectured in 1883 that
A002088(n) > 3n^2/Pi^2 for all n."

Formalization notes.
* A002088(n) is the sum of the totient function, Sum_{k=1..n} phi(k) (offset 0, with
  A002088(0) = 0). It is written `sumTotient n`, summing `Nat.totient` over `Finset.Icc 1 n`.
* "For all n" is taken over n >= 1, as A285022 has offset 1 (for n = 0 both sides are 0
  and the strict inequality is trivially false, which is not what was meant).
* The comparison is made in the reals, with `Real.pi`.
-/

namespace OMA.S_oeis_a285022

/-- A002088(n) = Sum_{k=1..n} phi(k). -/
def sumTotient (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.totient k

theorem main : ∀ n : ℕ, 1 ≤ n → (sumTotient n : ℝ) > 3 * (n : ℝ) ^ 2 / Real.pi ^ 2 := by
  sorry

end OMA.S_oeis_a285022
