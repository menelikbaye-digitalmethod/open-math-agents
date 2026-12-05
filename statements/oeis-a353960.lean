import Mathlib

/-!
# OEIS A353960: multiply by the occurrence count, or apply floor(n/d(n)) on first occurrences

Source: https://oeis.org/A353960
Credit: Sudharsan Rajendiran

A353960 is defined by `a(1) = 1`; thereafter, if `a(n)` has occurred `k > 1` times among
`a(1), ..., a(n)`, then `a(n+1) = k * a(n)`, and if `a(n)` is a first occurrence then
`a(n+1) = A078709(a(n)) = floor(a(n) / d(a(n)))`, where `d` is the number of divisors.

Let `C(m)` be the number of occurrences of `m` in the sequence. David James Sycamore conjectured
that `C(m) = A125057(m) + k`, where `k` is the number of divisors `d` of `m` with
`1 < d ≤ C(m/d)`, and `A125057(m)` is the number of positive integers `j` with
`floor(j / d(j)) = m`.

Conventions and choices: the sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is an unused junk value),
built from the list of its first terms. Since `C(m)` is a cardinality, we state that the set of
positions `n ≥ 1` with `a n = m` is finite and has exactly the conjectured size. We state the
conjecture for `m ≥ 2` only: for `m = 1` it fails as printed, because the initial term `a(1) = 1`
is neither a consequence of a novel term nor of a repeat term (the entry lists `C(1) = 6`, while
`A125057(1) = 5` and no divisor `d > 1` of `1` exists).
-/

namespace OMA.S_oeis_a353960

/-- The next term after the list `l` of terms so far (newest last): with `x` the last term and
`k` the number of occurrences of `x` in `l`, it is `k * x` if `k > 1`, else `x / d(x)`. -/
def next (l : List ℕ) : ℕ :=
  let x := l.getLastD 0
  if 1 < l.count x then l.count x * x else x / (Nat.divisors x).card

/-- `terms n` is the list `[a(1), ..., a(n+1)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- A353960(n) for `n ≥ 1` (offset 1); `a 0` is junk. -/
def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- `C m`: the number of occurrences of `m` in the sequence. -/
noncomputable def C (m : ℕ) : ℕ := Set.ncard {n : ℕ | 1 ≤ n ∧ a n = m}

/-- A125057(m): the number of positive integers `j` with `floor(j / d(j)) = m`. -/
noncomputable def A125057 (m : ℕ) : ℕ :=
  Set.ncard {j : ℕ | 0 < j ∧ j / (Nat.divisors j).card = m}

/-- Sycamore's conjecture for `m ≥ 2`: `m` occurs finitely often and `C(m) = A125057(m) + k`,
where `k` counts the divisors `d` of `m` with `1 < d ≤ C(m/d)`. -/
theorem main : ∀ m : ℕ, 2 ≤ m →
    Set.Finite {n : ℕ | 1 ≤ n ∧ a n = m} ∧
      C m = A125057 m + ((Nat.divisors m).filter (fun d => 1 < d ∧ d ≤ C (m / d))).card := by
  sorry

end OMA.S_oeis_a353960
