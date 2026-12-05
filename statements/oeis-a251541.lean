import Mathlib

/-!
# OEIS A251541: index of the first term of the Yellowstone permutation divisible by prime(n)

Source: https://oeis.org/A251541
Credit: Sudharsan Rajendiran

A251541(n) (offset 1) is the index of the first term in A098550 that is divisible by the `n`-th
prime, where A098550 is the Yellowstone permutation: `A098550(n) = n` for `n ≤ 3`, and for `n > 3`,
`A098550(n)` is the smallest number not already used that shares a factor with `A098550(n-2)` but
has no common factor with `A098550(n-1)`. A251239(n) is the `n`-th smallest index `m` such that
`A098550(m)` is prime. Reinhard Zumkeller conjectured (Dec 15 2014) that for `n > 4`,
`a(n) = A251239(n) - 2`; this is the statement formalized here. (His Conjecture 1, that the sequence
equals the first column of A251716, holds by the definitions of A251716 and A251637 and is not
restated.)

Conventions: `terms k` is the list of the first `k + 3` terms of A098550, newest first, and
`yellowstone n` (offset 1) reads term `n` from it. `prime n` is the `n`-th prime (`prime 1 = 2`),
`a n` is the least index `m ≥ 1` with `prime n ∣ yellowstone m`, and `b n` (A251239, offset 1) is
`Nat.nth` of the set of indices `m ≥ 1` with `yellowstone m` prime, at position `n - 1`. The
definitions reproduce the listed data, and the conjecture was checked numerically for `5 ≤ n ≤ 46`.
-/

namespace OMA.S_oeis_a251541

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

/-- The `n`-th prime, `prime 1 = 2` (offset 1). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A251541(n): the index of the first term of A098550 divisible by the `n`-th prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ prime n ∣ yellowstone m}

/-- A251239(n): the `n`-th smallest index `m ≥ 1` such that A098550(m) is prime. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth (fun m => 1 ≤ m ∧ (yellowstone m).Prime) (n - 1)

theorem main : ∀ n : ℕ, 4 < n → a n + 2 = b n := by
  sorry

end OMA.S_oeis_a251541
