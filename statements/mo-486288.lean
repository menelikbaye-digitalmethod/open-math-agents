import Mathlib

/-!
# Iterative prime-generating algorithm

Source: https://mathoverflow.net/questions/486288 (asked by Dev Sharma)

Let `p` be a prime. The question claims that if `k` is the smallest number greater than `p`
such that `(p!)^k + (k!)^p` is not divisible by `k`, then `k` is the next prime after `p`; that is,
`p_{n+1} = min { k > p : (p_n!)^k + (k!)^(p_n) ≢ 0 (mod k) }` generates the primes in order.

Formalization notes:
* `main` says that for every prime `p` and every natural number `k`, `k` is the least element of
  `{k | p < k ∧ ¬ k ∣ (p!)^k + (k!)^p}` if and only if `k` is the least prime greater than `p`
  (the least element of `{k | p < k ∧ k.Prime}`).
-/

namespace OMA.S_mo_486288

/-- The least `k > p` with `k ∤ (p!)^k + (k!)^p` is exactly the least prime `k > p`. -/
theorem main : ∀ p k : ℕ, p.Prime →
    (IsLeast {k : ℕ | p < k ∧ ¬ k ∣ (p.factorial) ^ k + (k.factorial) ^ p} k ↔
      IsLeast {k : ℕ | p < k ∧ k.Prime} k) := by
  sorry

end OMA.S_mo_486288
