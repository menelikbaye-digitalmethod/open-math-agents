import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth

/-!
# A342011: Prime quotients of consecutive colossally abundant numbers (A004490)

Source: https://oeis.org/A342011
Credit: @scipher888

Conjecture (from A342011, citing Lagarias): For every `n ≥ 1`, the quotient
`A004490(n + 1) / A004490(n)` of consecutive colossally abundant numbers is prime
(i.e. `A004490(n + 1) = p * A004490(n)` for some prime `p`).
-/

namespace OMA.S_oeis_a342011

/-- `m` is a colossally abundant number (OEIS A004490): `m > 1` and there exists `ε > 0`
such that `σ(m) / m^(1 + ε) ≥ σ(k) / k^(1 + ε)` for all `k > 1`. -/
def IsColossallyAbundant (m : ℕ) : Prop :=
  1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

/-- OEIS A004490 (1-indexed): the increasing sequence of colossally abundant numbers. -/
noncomputable def a004490 (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth IsColossallyAbundant (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ a004490 (n + 1) = p * a004490 n := by
  sorry

end OMA.S_oeis_a342011
