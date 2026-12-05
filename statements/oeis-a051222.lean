import Mathlib

/-!
# OEIS A051222: Numbers k such that Bernoulli number B_k has denominator 6

Source: https://oeis.org/A051222
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: When `(p + q^b) / 2` is required to be prime, with `p` prime and `q ≥ 5` prime,
every such prime `p` is congruent to `1 (mod 12)` if and only if the Bernoulli number `B_b`
has denominator 6.
-/

namespace OMA.S_oeis_a051222

theorem main :
    ∀ b : ℕ,
      (bernoulli b).den = 6 ↔
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 5 ≤ q →
          2 ∣ (p + q ^ b) → Nat.Prime ((p + q ^ b) / 2) → p % 12 = 1 := by
  sorry

end OMA.S_oeis_a051222
