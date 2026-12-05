import Mathlib

/-!
# A398220: Minimum diameter of an admissible nondegenerate Hilbert cube of dimension n: least s(1) + ... + s(n) over positive integers s(1) <

Source: https://oeis.org/A398220

Formalization: AI-generated with OpenAI Codex (gpt-6.1-terra), orchestrated by Claude Code, submitted by Fran Suskovic Stipanovic (@hungryfish123).

The source says that a set of 2^n primes, each greater than 2^n, is admissible.
Here n is any natural number, and the set is a Finset of natural numbers with exactly 2^n elements.
Admissibility means that for every prime modulus p there is a natural number r below p that is not the remainder of any element modulo p.
The statements dependent on the Hardy-Littlewood prime k-tuple conjecture are not formalized.
-/

namespace OMA.S_oeis_a398220

theorem main : ∀ (n : ℕ) (H : Finset ℕ),
    H.card = 2 ^ n → (∀ x ∈ H, Nat.Prime x ∧ 2 ^ n < x) →
    ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ H, x % p ≠ r := by
  sorry

end OMA.S_oeis_a398220
