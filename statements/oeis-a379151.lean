import Mathlib

/-!
# A379151: binary weights of the Catalan numbers

Source: https://oeis.org/A379151

Credit: @max-otc

Claim: with a(n) = number of 1s in the binary expansion of the Catalan number C(n), n ≥ 0,
the partial sums satisfy Sum_{k=1..n} a(k) ~ n^2 / 2 as n tends to infinity.
Conventions: offset 0; the sum runs over k = 1..n; asymptotic equivalence is over the reals.
-/

namespace OMA.S_oeis_a379151

/-- a(n) = binary weight (number of 1 bits) of the n-th Catalan number, offset 0. -/
def a (n : ℕ) : ℕ := (Nat.digits 2 (Nat.centralBinom n / (n + 1))).sum

/-- Conjecture: Sum_{k=1..n} a(k) ~ n^2 / 2. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2 / 2) := by
  sorry

end OMA.S_oeis_a379151
