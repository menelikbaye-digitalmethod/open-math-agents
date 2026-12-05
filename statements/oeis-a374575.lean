import Mathlib

/-!
# OEIS A374575: consecutive coprime pairs with primorial radical of triple products

Source: https://oeis.org/A374575
Credit: Sudharsan Rajendiran

A374575 is the lexicographically earliest infinite sequence of distinct positive integers such that
for any triple `i, j, k` of consecutive terms, `gcd(j, k) = 1` and `rad(i*j*k)` is a primorial
number. Equivalently (as in the entry), `a(1), a(2), a(3) = 1, 2, 3` and for `n ≥ 4`, `a(n)` is the
least unused `k` with `gcd(a(n-1), k) = 1` and `rad(a(n-2) * a(n-1) * k)` a primorial. The entry
states that the sequence is conjectured to be a permutation of the positive integers with the primes
in order. We state both parts: it is a permutation of the positive integers, and primes appear in
increasing order (if `a(m)` and `a(n)` are primes with `a(m) < a(n)`, then `m < n`).

Conventions: the greedy rule never gets stuck (suitable `k` always exist), so the greedy sequence is
the lexicographically earliest infinite one. The sequence is built as a list of its terms
(`terms k` holds `a(1), ..., a(k+2)`); `a n` reads the `n`-th term (offset 1), with junk value `0`
at `n = 0`. `rad x` is the product of the distinct primes dividing `x`; a primorial number is
`primorial m` for some `m` (this includes `1`). The rule from `[1, 2]` gives `a(3) = 3`.
-/

namespace OMA.S_oeis_a374575

/-- The radical: the product of the distinct prime factors. -/
def rad (x : ℕ) : ℕ :=
  x.primeFactors.prod id

/-- The next term after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k | 0 < k ∧ k ∉ L ∧ Nat.Coprime (L.getD (L.length - 1) 0) k ∧
    ∃ m, rad (L.getD (L.length - 2) 0 * L.getD (L.length - 1) 0 * k) = primorial m}

/-- `terms k` is the list `[a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A374575(n), offset 1 (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (a m).Prime → (a n).Prime → a m < a n → m < n := by
  sorry

end OMA.S_oeis_a374575
