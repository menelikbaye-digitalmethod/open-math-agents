import Mathlib

/-!
# A bounded-variable Diophantine definition of the divisor sum

Source: https://mathoverflow.net/questions/291045
Credit: @romechenko

The first two polynomial coordinates are the dividend and the candidate
sum. The remaining coordinates are positive-integer witnesses. The
universal pairs of Jones give a definition with nine witnesses, or a
definition with 58 witnesses and degree at most eight after substituting
a quadratic pairing function for the single encoded input.
-/

namespace OMA.S_mo_291045

open scoped BigOperators

def valuesWithWitnesses {k : ℕ} (n c : ℕ) (x : Fin k → ℕ) : Fin (2 + k) → ℤ :=
  fun i => i.addCases (fun j => if j = 0 then (n : ℤ) else (c : ℤ)) fun j => x j

def DescribesDivisorSum {k : ℕ} (p : MvPolynomial (Fin (2 + k)) ℤ) : Prop :=
  ∀ n c : ℕ, 0 < n →
    (c = ∑ d ∈ n.divisors, d) ↔
      ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ MvPolynomial.eval (valuesWithWitnesses n c x) p = 0

theorem main :
    (∃ p : MvPolynomial (Fin (2 + 9)) ℤ, DescribesDivisorSum p) ∧
    (∃ p : MvPolynomial (Fin (2 + 58)) ℤ, p.totalDegree ≤ 8 ∧ DescribesDivisorSum p) := by
  sorry

end OMA.S_mo_291045
