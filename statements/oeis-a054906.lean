import Mathlib

/-!
# A054906: Equivalence of three minimal-solution definitions for gap 2n

Source: https://oeis.org/A054906
Credit: @Rickxscz

For `n ≥ 1` (offset 1), OEIS A054906 gives three definitions conjectured to coincide:
1. Least positive integer `x` such that `σ(x + 2n) = σ(x) + 2n`.
2. Least positive integer `x` such that `φ(x + 2n) = φ(x) + 2n`.
3. Least prime `p` such that `p + 2n` is also prime (OEIS A020483).

Conventions:
- Offset is `1`, so `main` quantifies over `n ≥ 1`.
- `ArithmeticFunction.sigma 1` is the sum-of-divisors function `σ`, `Nat.totient` is Euler's `φ`.
- Each minimal solution is formalized via `sInf` on `ℕ` (matching OEIS positive `x ≥ 1` and prime `p`).
-/

namespace OMA.S_oeis_a054906

/-- First definition: least positive `x` with `σ(x + 2n) = σ(x) + 2n`. -/
noncomputable def aSigma (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧
    ArithmeticFunction.sigma 1 (x + 2 * n) = ArithmeticFunction.sigma 1 x + 2 * n}

/-- Second definition: least positive `x` with `φ(x + 2n) = φ(x) + 2n`. -/
noncomputable def aPhi (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ Nat.totient (x + 2 * n) = Nat.totient x + 2 * n}

/-- Third definition (A020483): least prime `p` such that `p + 2n` is also prime. -/
noncomputable def aPrime (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2 * n)}

/-- Conjecture (OEIS A054906): for all `n ≥ 1`, all three definitions coincide. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → aSigma n = aPhi n ∧ aSigma n = aPrime n := by
  sorry

end OMA.S_oeis_a054906
