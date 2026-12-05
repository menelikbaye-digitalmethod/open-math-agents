import Mathlib

/-!
# OEIS A358026: a three-case EKG-like sequence

Source: https://oeis.org/A358026
Credit: Sudharsan Rajendiran

A358026: let `G(n) = gcd(a(n-2), a(n-1))`, `a(1) = 1`, `a(2) = 2`, `a(3) = 3`. Thereafter, if
`G(n) = 1`, `a(n)` is the least novel `m` sharing a divisor with both `a(n-2)` and `a(n-1)`. If
`G(n) > 1` and every prime divisor of `a(n-1)` also divides `a(n-2)`, `a(n)` is the least novel `m`
prime to both `a(n-1)` and `a(n-2)`. Otherwise `a(n)` is the least novel multiple of any prime
divisor of `a(n-1)` which does not divide `a(n-2)`.

The OEIS entry conjectures that this is a permutation of the positive integers with the primes in
natural order (and that primes are the slowest numbers to appear; that informal part is not stated).
We state: `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`, and for `1 ≤ m < n` with `a m`, `a n` prime,
`a m < a n`.

Conventions: novel means positive and not among the previous terms; sharing a divisor means
`gcd > 1`. `terms k = [a(k+3), ..., a(1)]` (newest first), `terms 0 = [3, 2, 1]`; `next l` is the
least `m` satisfying the applicable case with `a(n-1) = l[0]`, `a(n-2) = l[1]` (taken as `sInf`).
`a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a358026

/-- The rule for the next term, given `j = a(n-1)`, `i = a(n-2)`. -/
def Rule (i j m : ℕ) : Prop :=
  (Nat.gcd i j = 1 ∧ 1 < Nat.gcd m i ∧ 1 < Nat.gcd m j) ∨
  (1 < Nat.gcd i j ∧ (∀ p : ℕ, p.Prime → p ∣ j → p ∣ i) ∧ Nat.gcd m i = 1 ∧ Nat.gcd m j = 1) ∨
  (1 < Nat.gcd i j ∧ (∃ p : ℕ, p.Prime ∧ p ∣ j ∧ ¬ p ∣ i) ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ j ∧ ¬ p ∣ i ∧ p ∣ m)

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Rule (l.getD 1 0) (l.getD 0 0) m}

/-- `terms k = [a(k+3), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358026(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n := by
  sorry

end OMA.S_oeis_a358026
