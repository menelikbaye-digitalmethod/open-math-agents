import Mathlib

/-!
# OEIS A354409: maximum value in the n-th row of A354408 (generalized menage numbers)

Source: https://oeis.org/A354409
Credit: Sudharsan Rajendiran

A354408 is the triangle of generalized menage numbers: `T(n, k)` (`n ≥ 2`, `1 ≤ k < n`) is the number
of permutations `pi` of `S_n` with `pi(i) ≠ i` and `pi(i) ≠ i + k (mod n)` for all `i`.
A354409(n) is the maximum of row `n`. The OEIS entry states two conjectures:
1. `a(n) = A000179(n)` if and only if `n` is prime;
2. (Pontus von Brömssen) `a(n) = T(n, A032742(n))` for `n ≠ 6`, where A032742(n) is the largest
   proper divisor of `n`.
We state both, for `n ≥ 2`, as a conjunction.

Conventions: permutations are `Equiv.Perm (Fin n)` with 0-indexed positions; `i + k (mod n)` is
`(i.val + k) % n`. The menage number A000179(n) for `n ≥ 2` is `T(n, 1)` (its definition: no
`pi(i) = i` and no `pi(i) = i + 1 mod n`). The largest proper divisor of `n ≥ 2` is `n / n.minFac`.
-/

namespace OMA.S_oeis_a354409

/-- `T(n, k)`: permutations of `Fin n` with `pi i ≠ i` and `pi i ≠ i + k mod n` for all `i`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    ∀ i : Fin n, (π i).val ≠ i.val ∧ (π i).val ≠ (i.val + k) % n).card

/-- A354409(n): the maximum of `T(n, k)` over `1 ≤ k < n`. -/
def a (n : ℕ) : ℕ := (Finset.Ico 1 n).sup fun k => T n k

/-- A000179(n) for `n ≥ 2`: the menage number `T(n, 1)`. -/
def menage (n : ℕ) : ℕ := T n 1

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n = menage n ↔ n.Prime)) ∧
      (∀ n : ℕ, 2 ≤ n → n ≠ 6 → a n = T n (n / n.minFac)) := by
  sorry

end OMA.S_oeis_a354409
