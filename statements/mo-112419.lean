import Mathlib

/-!
# A Lambert series identity for Euler's totient function
The question recalls the classical identity (Hardy and Wright, Theorem 309)
sum_{n >= 1} phi(n) x^n / (1 - x^n) = x / (1 - x)^2 for |x| < 1, with phi Euler's
totient function, and its consequence sum_{n >= 1} phi(n) / (2^n - 1) = 2 at x = 1/2.
The question itself asks for the value of the related sum with (2^n - 1)^2, which is
not formalized. This statement formalizes the recalled classical identity for real x with
|x| < 1, together with its x = 1/2 consequence.

Source: https://mathoverflow.net/questions/112419

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_112419

theorem main :
    (∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2) ∧
    ∑' n : ℕ+, (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) = 2 := by sorry

end OMA.S_mo_112419
