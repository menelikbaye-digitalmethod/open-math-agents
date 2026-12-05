import Mathlib

/-!
# OEIS A283051: n such that no prime k*2^n+1 (k odd) divides a Fermat number

Source: https://oeis.org/A283051
Credit: @max-otc

Claim (conjecture on the page): the sequence is infinite, i.e. there are infinitely many positive
integers n such that no prime of the form k*2^n + 1 with k odd divides any Fermat number
F(m) = 2^(2^m) + 1 with m >= 0.
Conventions: n ranges over positive naturals (offset 1); k ranges over odd naturals; m over all naturals.
Not stated here: the comment a(5) >= 18.
-/

namespace OMA.S_oeis_a283051

/-- `n` is in the sequence: `n ≥ 1` and no prime `k*2^n+1` with `k` odd divides any Fermat number. -/
def InSeq (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → (∃ k : ℕ, Odd k ∧ p = k * 2 ^ n + 1) →
    ∀ m : ℕ, ¬ (p ∣ 2 ^ (2 ^ m) + 1)

theorem main : {n : ℕ | InSeq n}.Infinite := by
  sorry

end OMA.S_oeis_a283051
