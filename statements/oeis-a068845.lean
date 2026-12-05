import Mathlib

/-!
# OEIS A068845: Final Digits of the Smallest Prime Starting with n! Are Noncomposite

Source: https://oeis.org/A068845
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

For $n \ge 1$, let $p$ be the smallest prime whose base-10 decimal expansion starts with
the decimal digits of $n!$ (with at least one extra digit appended, i.e., $p = n! \cdot 10^d + r$
for some $d \ge 1$ and $0 \le r < 10^d$), and let $a(n) = r$ be the integer formed by those
final digits.

Conjecture: For every $n \ge 1$, $a(n)$ is not composite (i.e., $a(n) = 1$ or $a(n)$ is prime).
-/

namespace OMA.S_oeis_a068845

/-- `StartsWithFac n p r` holds when `p = n! * 10^d + r` for some `d ≥ 1` and `r < 10^d`. -/
def StartsWithFac (n p r : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ r < 10 ^ d ∧ p = Nat.factorial n * 10 ^ d + r

/-- `IsLeastPrimeStartingWithFac n p r` holds when `p` is the least prime starting with `n!`
and `r` is the integer formed by its trailing digits. -/
def IsLeastPrimeStartingWithFac (n p r : ℕ) : Prop :=
  Nat.Prime p ∧ StartsWithFac n p r ∧
    ∀ q < p, Nat.Prime q → ∀ r', ¬ StartsWithFac n q r'

theorem main :
    ∀ n p r : ℕ, 1 ≤ n → IsLeastPrimeStartingWithFac n p r → r = 1 ∨ Nat.Prime r := by
  sorry

end OMA.S_oeis_a068845
