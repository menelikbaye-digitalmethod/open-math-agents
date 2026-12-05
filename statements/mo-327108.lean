import Mathlib

/-!
# Newman's conjecture on the partition function modulo `M`

Source: https://mathoverflow.net/questions/327108
Credit: @petepp2

Let `p(n)` be the partition function. Newman conjectured that for every positive integer `M` and
every residue `0 ≤ r ≤ M - 1` there are infinitely many `n` with `p(n) ≡ r (mod M)`. Ahlgren and
Boylan proved it for prime powers `M = ℓʲ`; the question asks about other cases, e.g. `M` a product
of two distinct primes.

We state Newman's conjecture. `p(n)` is the number of partitions of `n`, i.e. the cardinality of
`Nat.Partition n`.
-/

namespace OMA.S_mo_327108

/-- MathOverflow 327108 (Newman's conjecture): for every `M ≥ 1` and `0 ≤ r < M` there are
infinitely many `n` with `p(n) ≡ r (mod M)`. -/
theorem main : ∀ M : ℕ, 0 < M → ∀ r : ℕ, r < M →
    {n : ℕ | Fintype.card (Nat.Partition n) % M = r}.Infinite := by
  sorry

end OMA.S_mo_327108
