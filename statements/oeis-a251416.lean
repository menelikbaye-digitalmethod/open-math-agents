import Mathlib

/-!
# OEIS A251416: smallest number missing from the first n terms of the Yellowstone permutation

Source: https://oeis.org/A251416
Credit: Sudharsan Rajendiran

A251416(n) is the smallest positive integer not in `{A098550(1), ..., A098550(n)}`, where A098550 is
the Yellowstone permutation: `A098550(n) = n` for `n ≤ 3`, and for `n > 3`, `A098550(n)` is the
smallest number not already used that shares a factor with `A098550(n-2)` but has no common factor
with `A098550(n-1)`. Bradley Klee conjectures that after `a(30) = 18` all further terms are primes,
that every prime appears, and that the primes appear in increasing order.

Conventions: `terms k` is the list of the first `k + 3` terms of A098550, newest first, and
`yellowstone n` (offset 1) reads term `n` from it. The value `0` is excluded (the sequences consist of
positive integers), so `a n = sInf {m | 0 < m ∧ m ≠ yellowstone i for all 1 ≤ i ≤ n}`. Since `a` is
nondecreasing by construction, increasing order of the primes is stated as monotonicity from index 31
on, together with the claims that every term from index 31 on is prime and every prime occurs as a
term. The definitions reproduce the listed data (checked numerically for 400 terms).
-/

namespace OMA.S_oeis_a251416

/-- The next Yellowstone term after the list `L` (newest first): the least positive `m` not in `L`
with `gcd(m, L[0]) = 1` and `gcd(m, L[1]) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧ 1 < Nat.gcd m (L.getD 1 0)}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n), the Yellowstone permutation (offset 1). -/
noncomputable def yellowstone (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A251416(n): the smallest positive integer not among `A098550(1), ..., A098550(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m}

theorem main :
    (∀ n : ℕ, 30 < n → (a n).Prime) ∧
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p) ∧
    (∀ m n : ℕ, 30 < m → m ≤ n → a m ≤ a n) := by
  sorry

end OMA.S_oeis_a251416
