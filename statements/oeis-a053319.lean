import Mathlib

/-!
# A053319: Distance between the smaller members of successive twin prime pairs.

Source: https://oeis.org/A053319
Credit: @jsnider3

Formalizes the conjecture of Thomas Ordowski (Jul 21 2012) recorded in A053319:
a(n) < log(A014574(n))^3 for n > 2.

Conventions:
* Twin prime pairs are (p, p + 2) with both prime. With t(n) the smaller member of the n-th pair
  (t(1) = 3, t(2) = 5, t(3) = 11, ...), a(n) = t(n+1) - t(n) and A014574(n) = t(n) + 1 is the
  average of the n-th pair (offset 1 in both entries).
* n > 2 means t(n) >= 11. The statement a(n) < log(t(n) + 1)^3 says that the next twin pair after
  t(n) starts less than log(t(n) + 1)^3 later, i.e. that some smaller twin member q satisfies
  t(n) < q < t(n) + log(t(n) + 1)^3; it is stated in that form for every smaller twin member
  p >= 11, so that it does not presuppose infinitely many twin primes (it implies it).
* `log` is the natural logarithm. The bound fails at n = 2 (a(2) = 6 > log(6)^3 = 5.75...) and was
  checked for all twin pairs below 3*10^7.
-/

namespace OMA.S_oeis_a053319

/-- p is the smaller member of a twin prime pair. -/
def IsTwinLower (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- Ordowski's conjecture recorded in A053319. -/
theorem main : ∀ p : ℕ, IsTwinLower p → 11 ≤ p →
    ∃ q : ℕ, IsTwinLower q ∧ p < q ∧ ((q - p : ℕ) : ℝ) < Real.log ((p : ℝ) + 1) ^ 3 := by
  sorry

end OMA.S_oeis_a053319
