import Mathlib

/-!
# OEIS A179383: 2k - 1 for the record positions k of A179382

Source: https://oeis.org/A179383
Credit: Sudharsan Rajendiran

For odd `x`, `y` let `x <+> y = A000265(x + y)` (odd part of the sum). A179382(n) is the smallest
period of the pseudo-arithmetic progression `1, 1 <+> d, (1 <+> d) <+> d, ...` with difference
`d = 2n - 1`, i.e. the least `k ≥ 1` such that the `k`-th iterate of `t ↦ oddpart(t + d)` from 1
is 1 again. A179383(n) = `2 k(n) - 1`, where `k(n)` is the `n`-th position of a record of A179382
(offset 1; `1, 5, 9, 11, 13, 19, 25, ...`).

Vladimir Shevelev's conjectures (Jul 14 2010):
1. The sequence consists of primes and squares of primes;
2. The set of squares is finite;
3. A prime `p ≥ 5` is in the sequence iff 2 is a primitive root mod `p` (A001122);
4. There exists `l` such that A179383(n) = A139099(n + l) for `n > l`.
A139099 lists the numbers `2n + 1` (`n ≥ 0`) at which A002326(n), the multiplicative order of 2
mod `2n + 1`, takes a record value (offset 1; `1, 3, 5, 9, 11, ...`).

Conventions: a record position is a `k ≥ 1` whose value is strictly larger than all values at
positions `1 ≤ j < k` (for A139099: all `0 ≤ j < n`); the `n`-th one is `Nat.nth _ (n - 1)`. Since
A179383(1) = 1 is neither a prime nor a prime square, conjecture 1 is stated for `n ≥ 2`. The
multiplicative order of 2 mod `m` is `orderOf (2 : ZMod m)` (equal to 1 for `m = 1`, as in
A002326(0) = 1).
-/

namespace OMA.S_oeis_a179383

/-- One step of the pseudo-arithmetic progression with difference `d`: `t ↦ oddpart(t + d)`. -/
def step (d t : ℕ) : ℕ := (t + d) / 2 ^ ((t + d).factorization 2)

/-- A179382(n): the least `k ≥ 1` with `(step (2n-1))^[k] 1 = 1`. -/
noncomputable def P (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ (step (2 * n - 1))^[k] 1 = 1}

/-- `k ≥ 1` is a record position of A179382. -/
def IsRecP (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → P j < P k

/-- A179383(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := 2 * Nat.nth IsRecP (n - 1) - 1

/-- `n ≥ 0` is a record position of A002326 (order of 2 mod `2n + 1`). -/
def IsRecOrd (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → orderOf (2 : ZMod (2 * j + 1)) < orderOf (2 : ZMod (2 * n + 1))

/-- A139099(m), offset 1. -/
noncomputable def b (m : ℕ) : ℕ := 2 * Nat.nth IsRecOrd (m - 1) + 1

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n).Prime ∨ ∃ p : ℕ, p.Prime ∧ a n = p ^ 2) ∧
    {n : ℕ | 1 ≤ n ∧ IsSquare (a n)}.Finite ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      ((∃ n : ℕ, 1 ≤ n ∧ a n = p) ↔ orderOf (2 : ZMod p) = p - 1)) ∧
    (∃ l : ℕ, ∀ n : ℕ, l < n → a n = b (n + l)) := by
  sorry

end OMA.S_oeis_a179383
