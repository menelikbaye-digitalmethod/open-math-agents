import Mathlib

/-!
# Odd perfect numbers: the class of `σ(m²)` modulo 4

Status: known result (Shi-Chao Chen and Hao Luo, Odd multiperfect numbers, Theorem 3.3; quoted
in an answer on the MathOverflow question, 2018).

Source: https://mathoverflow.net/questions/310919
Credit: @ivillar

Question (Jose Arnaldo B. Dris, MathOverflow, September 2018). Let `n = p^k m²` be an odd
perfect number in Euler's form: `p` is the special prime, `p ≡ k ≡ 1 (mod 4)` and
`gcd(p, m) = 1`. Since `σ(m²)` is odd, it is `≡ 1` or `≡ 3 (mod 4)`. Which of the two classes is
impossible? The asker's update proposes: if `p ≡ k ≡ 1 (mod 8)` then `σ(m²) ≡ 3 (mod 4)` is
impossible; if `p ≡ 1` and `k ≡ 5 (mod 8)` then `σ(m²) ≡ 1 (mod 4)` is impossible; if `p ≡ 5`
and `k ≡ 1 (mod 8)` then `σ(m²) ≡ 1 (mod 4)` is impossible; if `p ≡ k ≡ 5 (mod 8)` then
`σ(m²) ≡ 3 (mod 4)` is impossible.

The answer (Chen and Luo): `σ(m²) ≡ 1 (mod 4)` holds if and only if `p ≡ k (mod 8)`, and
`σ(m²) ≡ 3 (mod 4)` holds if and only if `p ≡ k + 4 (mod 8)`. This contains all four claims of
the update, and `main` states it.

Formalization notes:
* `σ` is `ArithmeticFunction.sigma 1`; `n = p ^ k * m ^ 2` is an odd perfect number when it is odd
  and `σ(n) = 2 n`.
* The hypotheses are exactly the ones of the question: `p` prime, `p % 4 = 1`, `k % 4 = 1`,
  `gcd(p, m) = 1`.
-/

namespace OMA.S_mo_310919

open ArithmeticFunction

theorem main : ∀ p k m : ℕ, p.Prime → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    Odd (p ^ k * m ^ 2) → sigma 1 (p ^ k * m ^ 2) = 2 * (p ^ k * m ^ 2) →
    (sigma 1 (m ^ 2) % 4 = 1 ↔ p % 8 = k % 8) ∧
    (sigma 1 (m ^ 2) % 4 = 3 ↔ p % 8 = (k + 4) % 8) := by
  sorry

end OMA.S_mo_310919
