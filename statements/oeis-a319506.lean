import Mathlib

/-!
# OEIS A319506: numbers 2p or 3p between consecutive triangular numbers

Source: https://oeis.org/A319506
Credit: Sudharsan Rajendiran

A319506(n) is the number of numbers of the form `2p` or `3p` (`p` prime) in `(T(n-1), T(n)]`, where
`T(m) = m(m+1)/2`. Ralf Steiner (Sep 2018) conjectured:
1) for `k ≥ 1` each of the intervals `(T(2k-1), T(2k+1)]` and `(T(2k), T(2k+2)]` contains some
`2 p_i` and some `3 p_j` with primes `p_i ≠ p_j`;
2) for `k ≥ 3` each interval `(T(k-1), T(k)]` contains some `2 p_i` or some `3 p_j`;
3) for `k ≥ 2` each interval `(T(2k-1), T(2k)]` contains some `3 p_j`;
4) for `k ≥ 1` each interval `(T(2k), T(2k+1)]` contains some `2 p_i`.
We state all four as a conjunction.

Conventions: `T m = m * (m + 1) / 2`; the half-open interval `(u, v]` is `u < x ∧ x ≤ v`.
-/

namespace OMA.S_oeis_a319506

/-- The triangular number `T(m)`. -/
def T (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Some number `c * p` with `p` prime lies in `(u, v]`. -/
def HasMul (c u v : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ u < c * p ∧ c * p ≤ v

/-- `(u, v]` contains `2 p` and `3 q` for some primes `p ≠ q`. -/
def HasPair (u v : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u < 2 * p ∧ 2 * p ≤ v ∧ u < 3 * q ∧ 3 * q ≤ v

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      HasPair (T (2 * k - 1)) (T (2 * k + 1)) ∧ HasPair (T (2 * k)) (T (2 * (k + 1)))) ∧
    (∀ k : ℕ, 3 ≤ k → HasMul 2 (T (k - 1)) (T k) ∨ HasMul 3 (T (k - 1)) (T k)) ∧
    (∀ k : ℕ, 2 ≤ k → HasMul 3 (T (2 * k - 1)) (T (2 * k))) ∧
    (∀ k : ℕ, 1 ≤ k → HasMul 2 (T (2 * k)) (T (2 * k + 1))) := by
  sorry

end OMA.S_oeis_a319506
