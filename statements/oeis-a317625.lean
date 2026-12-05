import Mathlib

/-!
# OEIS A317625: a(n) = Sum_{k=1..n} phi(floor(n/k))

Source: https://oeis.org/A317625

Credit: @max-otc

Claim: the cautious conjecture a(n) ~ n*log(n)/zeta(2), as n tends to infinity.
Conventions: offset 1; a(n) = sum over k in 1..n of Nat.totient (n / k), with natural-number floor division; zeta(2) is riemannZeta 2 (real part taken).
Not stated here: the proven upper and lower bounds.
-/

namespace OMA.S_oeis_a317625

/-- a(n) = Sum_{k=1..n} phi(floor(n/k)). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.totient (n / k)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n / (riemannZeta 2).re) := by
  sorry

end OMA.S_oeis_a317625
