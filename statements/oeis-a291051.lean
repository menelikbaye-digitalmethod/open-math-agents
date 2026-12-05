import Mathlib

/-!
# OEIS A291051: smallest k with psi(k) = n phi(k)

Source: https://oeis.org/A291051
Credit: Sudharsan Rajendiran

A291051(n) (offset 1) is the smallest number `k` such that `psi(k) = n * phi(k)`, where `psi` is the
Dedekind psi function (A001615) and `phi` is Euler's totient (A000010), or `0` if no such `k`
exists. Altug Alkan (Aug 2017) asks, in analogy with the conjecture that A055234(n) > 0 for each
`n`, whether `a(n) > 0` for all `n`; we state the affirmative answer: for every `n ≥ 1` there is
`k ≥ 1` with `psi(k) = n * phi(k)`.

Conventions: `psi k = k * Prod_{p | k} (1 + 1/p)` is computed in `ℕ` as
`(Prod_{p | k} (p + 1)) * (k / Prod_{p | k} p)` (the division is exact); `psi 1 = 1`.
-/

namespace OMA.S_oeis_a291051

/-- The Dedekind psi function A001615. -/
def psi (k : ℕ) : ℕ := (∏ p ∈ k.primeFactors, (p + 1)) * (k / ∏ p ∈ k.primeFactors, p)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ psi k = n * Nat.totient k := by
  sorry

end OMA.S_oeis_a291051
