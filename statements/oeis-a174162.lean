import Mathlib

/-!
# OEIS A174162: smallest new prime divisor of 2 k a(n-1) + 1 with minimal k

Source: https://oeis.org/A174162
Credit: Sudharsan Rajendiran

A174162 (offset 1): `a(1) = 2`; for `n ≥ 2`, let `k = k(n) ≥ 1` be the least integer such that
`2 k a(n-1) + 1` has a prime divisor not already in the sequence; then `a(n)` is the smallest such
prime divisor. Vladimir Shevelev (March 2010) conjectures that 1) the sequence is a permutation of
the primes, and 2) `k(n)` runs through all positive integers. We state both, as a conjunction.

Conventions: `terms m` lists `a(1), ..., a(m+1)`, newest first. A valid `k` always exists (any
`k` divisible by all earlier terms makes `2 k a(n-1) + 1` coprime to them), so `kmin` and the
next term are taken as `sInf`. Conjecture 1 is `Set.BijOn a {n | 1 ≤ n} {p | p.Prime}`;
conjecture 2 says every `k ≥ 1` equals `k(n)` for some `n ≥ 2`. This reproduces
`2, 5, 11, 23, 47, ...`.
-/

namespace OMA.S_oeis_a174162

/-- Given the earlier terms `l` (newest first), the least `k ≥ 1` such that
`2 k (head l) + 1` has a prime divisor not in `l`. -/
noncomputable def kmin (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ 2 * k * l.headD 0 + 1 ∧ p ∉ l}

/-- The next term: the smallest prime divisor of `2 (kmin l) (head l) + 1` not in `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∣ 2 * kmin l * l.headD 0 + 1 ∧ p ∉ l}

/-- The terms `a(1), ..., a(m+1)` of A174162, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | m + 1 => next (terms m) :: terms m

/-- A174162(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- `k(n)` for `n ≥ 2`: the minimal `k` used to produce `a(n)`. -/
noncomputable def k (n : ℕ) : ℕ := kmin (terms (n - 2))

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} ∧
    ∀ j : ℕ, 1 ≤ j → ∃ n : ℕ, 2 ≤ n ∧ k n = j := by
  sorry

end OMA.S_oeis_a174162
