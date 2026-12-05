import Mathlib

/-!
# OEIS A244272: Lenstra's heuristic asymptotic for Mersenne prime exponents

Source: https://oeis.org/A244272 (OEIS Foundation, CC BY-SA 4.0).

Entry A244272 is the decimal expansion of `exp(γ) / log(2)`. Its comment states:
Let `M(n)` denote the number of primes `p ≤ n` for which `2^p - 1` is prime.
It is conjectured that `M(n) → ∞` and that
`M(n) ~ exp(γ) / log(2) * log(n)`.

Formalization notes:
* `p` ranges over prime exponents, exactly as in the comment, rather than over the Mersenne
  primes themselves.
* `γ` is Mathlib's `Real.eulerMascheroniConstant`.
* The asymptotic is `Asymptotics.IsEquivalent` for the corresponding real sequences.
-/

namespace OMA.S_oeis_a244272

open Asymptotics Filter

/-- The number of prime exponents `p ≤ n` for which `2^p - 1` is prime. -/
noncomputable def M (n : ℕ) : ℕ :=
  {p : ℕ | p ≤ n ∧ p.Prime ∧ Nat.Prime (2 ^ p - 1)}.ncard

/-- Lenstra's conjectured growth and asymptotic for Mersenne prime exponents. -/
theorem main :
    Tendsto M atTop atTop ∧
    (fun n : ℕ => (M n : ℝ)) ~[atTop]
      (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) := by
  sorry

end OMA.S_oeis_a244272
