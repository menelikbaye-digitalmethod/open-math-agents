import Mathlib

/-!
# OEIS A160434: Least k such that the k-th prime after primorial + 1, minus the primorial, is not prime

Source: https://oeis.org/A160434
Credit: Sudharsan Rajendiran

A160434(n) (offset 0) is the least number `k` such that (`k`-th prime after `A002110(n) + 1`) minus
`A002110(n)` is not a prime, where `A002110(n)` is the `n`-th primorial (the product of the first
`n` primes). The entry states that the conjecture on the fortunate numbers (Fortune's conjecture)
rephrased with `a(n)` is `a(n) ≥ 2` for all `n ≥ 0`. We state `2 ≤ a n` for all `n`.

Conventions: `prim n = ∏_{i < n} Nat.nth Nat.Prime i` (so `prim 0 = 1`). The `k`-th prime after
`prim n + 1` (for `k ≥ 1`) is `Nat.nth (fun q => q.Prime ∧ prim n + 1 < q) (k - 1)`. `a n` is the
`sInf` of the indices `k ≥ 1` for which the difference with `prim n` is not prime (if this set were
empty, `sInf` would give `0`, and the statement would then be false, so it also asserts that such a
`k` exists).
-/

namespace OMA.S_oeis_a160434

/-- The `n`-th primorial A002110(n), the product of the first `n` primes. -/
noncomputable def prim (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The `k`-th prime greater than `prim n + 1` (for `k ≥ 1`). -/
noncomputable def q (n k : ℕ) : ℕ := Nat.nth (fun r => r.Prime ∧ prim n + 1 < r) (k - 1)

/-- A160434(n). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ ¬ (q n k - prim n).Prime}

theorem main : ∀ n : ℕ, 2 ≤ a n := by
  sorry

end OMA.S_oeis_a160434
