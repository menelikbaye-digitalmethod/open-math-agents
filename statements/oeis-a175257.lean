import Mathlib

/-!
# OEIS A175257: smallest prime p with 2^(p-1) ≡ 1 (mod a(1)*...*a(n-1)*p)

Source: https://oeis.org/A175257
Credit: Sudharsan Rajendiran

A175257(n) is the smallest prime `p` such that `2^(p-1) ≡ 1 (mod a(1) * ... * a(n-1) * p)`.
Thomas Ordowski conjectured (Mar 2019) that `a(n)` is also the smallest integer `k > 1` such that
`2^(k-1) ≡ 1 (mod a(0) * ... * a(n-1) * k)`, with `a(0) = 1`; i.e. no composite `k` below the
prime `a(n)` satisfies the congruence.

Conventions: offset 1. `prodTerms n = a(1) * ... * a(n)` (empty product 1, which also accounts for
the convention `a(0) = 1`), and `a n = nextTerm (prodTerms (n - 1))` for `n ≥ 1`. Congruences use
`Nat.ModEq`. If no admissible prime existed, `sInf` would give the junk value 0.
-/

namespace OMA.S_oeis_a175257

/-- The smallest prime `p` with `2^(p-1) ≡ 1 (mod M * p)`. -/
noncomputable def nextTerm (M : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ 2 ^ (p - 1) ≡ 1 [MOD M * p]}

/-- `prodTerms n = a(1) * ... * a(n)`. -/
noncomputable def prodTerms : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodTerms n * nextTerm (prodTerms n)

/-- A175257(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := nextTerm (prodTerms (n - 1))

/-- Conjecture (Ordowski): `a(n)` is the smallest integer `k > 1` with
`2^(k-1) ≡ 1 (mod a(0) * ... * a(n-1) * k)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = sInf {k : ℕ | 1 < k ∧ 2 ^ (k - 1) ≡ 1 [MOD prodTerms (n - 1) * k]} := by
  sorry

end OMA.S_oeis_a175257
