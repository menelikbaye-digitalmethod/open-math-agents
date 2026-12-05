import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

/-!
# What are the limits of the Erdős-Rankin method for covering intervals by arithmetic progressions?

Source: https://mathoverflow.net/questions/105477
Credit: @yhay81

The question asks how far the Erdős-Rankin method for large prime gaps can be pushed. It first
explains the point of the method: if the interval `[1, y]` is covered by arithmetic
progressions `a_p mod p` with primes `p < z`, then by the Chinese remainder theorem one can
choose `n` between `z` and `z + ∏_{p < z} p` with `n ≡ -a_p (mod p)` for every prime `p < z`;
then each of `n + 1, ..., n + y` is divisible by the difference of a progression that covers
it, so none of them is prime.

That reduction is stated here, for `z ≥ 2`: the covering hypothesis says that every `k` with
`1 ≤ k ≤ y` satisfies `k ≡ a_p (mod p)` for some prime `p < z`; the conclusion gives `n` with
`z < n ≤ z + ∏_{p < z prime} p`, `p ∣ n + a_p` for every prime `p < z`, and no prime among
`n + 1, ..., n + y`.

Not stated here: the question itself (the limits of the method, e.g. whether coverings of
length near `z^2` exist) and the bounds quoted in the comments.
-/

namespace OMA.S_mo_105477

/-- A covering of `[1, y]` by progressions `a_p mod p`, `p < z` prime, gives `y` consecutive
composite numbers `n + 1, ..., n + y` with `z < n ≤ z + ∏_{p < z} p`. -/
theorem main :
    ∀ (z y : ℕ) (a : ℕ → ℕ), 2 ≤ z →
      (∀ k, 1 ≤ k → k ≤ y → ∃ p, p.Prime ∧ p < z ∧ Nat.ModEq p k (a p)) →
        ∃ n, z < n ∧ n ≤ z + ∏ p ∈ (Finset.range z).filter Nat.Prime, p ∧
          (∀ p, p.Prime → p < z → p ∣ n + a p) ∧
          ∀ k, 1 ≤ k → k ≤ y → ¬ (n + k).Prime := by
  sorry

end OMA.S_mo_105477
