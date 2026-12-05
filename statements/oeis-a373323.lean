import Mathlib

/-!
# OEIS A373323: least novel k with primorial kernel of i*j*k and an omega constraint

Source: https://oeis.org/A373323
Credit: Sudharsan Rajendiran

A373323: `a(1), a(2) = 1, 2`; let `i = a(n-2)`, `j = a(n-1)`. For `n > 2`, `a(n)` is the least novel
`k` (with `omega(k) ≠ w` if `omega(i) = omega(j) = w`, where `omega = A001221`) such that
`rad(i*j*k)` (A007947) is a primorial number (A002110). The OEIS entry conjectures that the sequence
is a permutation of the positive integers with the primes in order. We state:
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`, and for `1 ≤ m < n` with `a m`, `a n` prime, `a m < a n`.

Conventions: `rad x` is a primorial (product of the first `t` primes, `t ≥ 0`) exactly when every
prime `p` not exceeding some prime factor `q` of `x` also divides `x`. `terms k = [a(k+2), ..., a(1)]`
(newest first), `terms 0 = [2, 1]`; novel means positive and not among the previous terms; `next l`
is `sInf` of the admissible `k` (e.g. `k` = a large primorial is admissible). `a n` is
`(terms n).reverse.getD (n - 1) 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a373323

/-- `omega n`, the number of distinct prime factors (A001221). -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- The squarefree kernel of `x` is a primorial number. -/
def PrimorialKernel (x : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q ∣ x → p ∣ x

/-- The next term after the terms `l` (newest first): `j = l[0]`, `i = l[1]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    (omega (l.getD 1 0) = omega (l.getD 0 0) → omega k ≠ omega (l.getD 0 0)) ∧
    PrimorialKernel (l.getD 1 0 * l.getD 0 0 * k)}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A373323(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n := by
  sorry

end OMA.S_oeis_a373323
