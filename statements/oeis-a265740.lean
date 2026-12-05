import Mathlib

/-!
# OEIS A265740: digits of consecutive terms appear in the decimal expansion of their quotient

Source: https://oeis.org/A265740
Credit: Sudharsan Rajendiran

A265740: `a(1) = 1`; `a(n+1)` is the smallest positive integer not yet used such that all the
digits of `a(n)` and `a(n+1)` are present in the decimal expansion (including any leading and
trailing zeros) of `a(n)/a(n+1)`. The entry conjectures that the sequence is a permutation of the
positive integers.

Conventions: the digit set of the decimal expansion of `p/q` (`p, q ≥ 1`) consists of the decimal
digits of the integer part `p / q` (the single leading digit `0` when `p < q`) together with all
fractional digits `(10^k * p / q) % 10` for `k ≥ 1`; a terminating expansion is padded with
trailing zeros, so its fractional digits include `0`. This reading reproduces the listed data
(checked for all 67 data terms). The sequence is built as a list of terms, newest first;
`a n` is defined for `n ≥ 1` (`a 0` is junk). The conjecture is
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a265740

/-- The set of digits occurring in the decimal expansion of `p/q`, including the leading zero of
the integer part when `p < q` and trailing zeros of a terminating expansion. -/
def digitSet (p q : ℕ) : Set ℕ :=
  {d | (p / q = 0 ∧ d = 0) ∨ d ∈ Nat.digits 10 (p / q) ∨ ∃ k : ℕ, 1 ≤ k ∧ (10 ^ k * p / q) % 10 = d}

/-- All the digits of `x` and of `m` occur in the decimal expansion of `x/m`. -/
def Ok (x m : ℕ) : Prop :=
  ∀ d : ℕ, (d ∈ Nat.digits 10 x ∨ d ∈ Nat.digits 10 m) → d ∈ digitSet x m

/-- The next term after the list `l` of terms so far (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ Ok (l.headD 0) m}

/-- `terms k` is `[a(k+1), a(k), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A265740(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- A265740 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a265740
