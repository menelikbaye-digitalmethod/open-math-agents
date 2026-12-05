import Mathlib

/-!
# A088164: Mestrovic's power-sum characterization of Wolstenholme primes

Source: https://oeis.org/A088164
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A088164: Wolstenholme primes: primes p such that binomial(2p-1,p-1) == 1 (mod p^4).

Statement:
Romeo Mestrovic conjectures that p is a Wolstenholme prime if and only if
S_{p-2}(p) == 0 (mod p^3), where S_k(i) denotes the sum of the k-th powers of the positive
integers up to and including (i-1) (Mestrovic, 2012, conjecture 2.10).
-/

namespace OMA.S_oeis_a088164

theorem main :
    ∀ p : ℕ, Nat.Prime p →
      (Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4] ↔
        (∑ j ∈ Finset.Ico 1 p, j ^ (p - 2)) ≡ 0 [MOD p ^ 3]) := by
  sorry

end OMA.S_oeis_a088164
