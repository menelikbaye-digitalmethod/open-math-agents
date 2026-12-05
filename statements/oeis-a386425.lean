import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A386425: Odd composites k such that sigma(k) has the same powerful part as k.

Source: https://oeis.org/A386425
Credit: @scipher888

Conjecture (referenced from A386424 Conjecture 1): There are no perfect squares in A386425,
i.e., no odd composite `k` that is a perfect square has `sigma(k)` with the same powerful
part (A057521) as `k`.
-/

namespace OMA.S_oeis_a386425

/-- The powerful part of `n` (OEIS A057521): the product of `p ^ e` over all primes `p`
with `e = v_p(n) ≥ 2`. -/
def powerfulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

/-- `k` belongs to OEIS A386425: `k` is an odd composite natural number such that `σ(k)`
has the same powerful part as `k`. -/
def InA386425 (k : ℕ) : Prop :=
  Odd k ∧ 1 < k ∧ ¬ Nat.Prime k ∧
    powerfulPart (ArithmeticFunction.sigma 1 k) = powerfulPart k

theorem main : ∀ k : ℕ, InA386425 k → ¬ IsSquare k := by
  sorry

end OMA.S_oeis_a386425
