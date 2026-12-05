import Mathlib

/-!
# OEIS A294392: e.g.f. exp(Sum_{n>=1} A001227(n) x^n), asymptotic conjecture

Source: https://oeis.org/A294392

Credit: @max-otc

Conjecture (Kotesovec): log(a(n)/n!) ~ sqrt(n*log(n)) as n tends to infinity.
Conventions: offset 0. A001227(n) is the number of odd divisors of n. a is defined by the
OEIS recurrence a(0)=1, a(n) = (n-1)! * Sum_{k=1..n} k*A001227(k)*a(n-k)/(n-k)!,
written in ℕ with (n-1)!/(n-k)! as Nat.descFactorial (n-1) (k-1), which is exact.
The values are built as a list of all earlier terms. The asymptotic equivalence is stated in ℝ.
-/

namespace OMA.S_oeis_a294392

/-- A001227: number of odd divisors of n. -/
def oddDivs (n : ℕ) : ℕ := ((Nat.divisors n).filter Odd).card

/-- List of the terms a(0), ..., a(m) of A294392, built by the OEIS recurrence
(index shift: n = m+1, k = i+1). -/
def seq : ℕ → List ℕ
  | 0 => [1]
  | (m+1) =>
    seq m ++ [∑ i ∈ Finset.range (m+1),
      m.descFactorial i * ((i+1) * oddDivs (i+1)) * (seq m).getD (m - i) 0]

/-- A294392(n). -/
def a (n : ℕ) : ℕ := (seq n).getD n 0

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((a n : ℝ) / (n.factorial : ℝ)))
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  sorry

end OMA.S_oeis_a294392
