import Mathlib

/-!
# OEIS A392505: an EKG-like sequence with distinct radicals of adjacent products

Source: https://oeis.org/A392505
Credit: Sudharsan Rajendiran

A392505: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused number such that `a(n)`
shares a factor with `a(n-1)` while `rad(a(n) * a(n-1))` has not previously occurred as the rad value
of the product of adjacent terms (`rad = A007947`, the squarefree kernel). The OEIS entry states the
conjecture that the sequence is a permutation of the positive integers; we state it as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first); `terms 0 = [2, 1]`.
`next l` is the least `m ≥ 1` not in `l`, with `gcd(m, head l) > 1`, and with `rad(m * head l)`
different from `rad(x * y)` for every adjacent pair `x, y` in `l`. Such an `m` always exists
(take `m = head l * p` for a prime `p` larger than every entry of `l`), so `sInf` is the least one.
`a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a392505

/-- The squarefree kernel `rad n = prod_{p | n} p` (A007947). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The rad values of the products of adjacent entries of a list. -/
def pastRads (l : List ℕ) : List ℕ :=
  (l.zip l.tail).map fun q => rad (q.1 * q.2)

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    rad (m * l.headD 0) ∉ pastRads l}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A392505(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a392505
