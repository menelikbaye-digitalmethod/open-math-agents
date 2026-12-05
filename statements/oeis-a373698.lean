import Mathlib

/-!
# OEIS A373698: smallest unused number sharing a factor with the largest odd divisor of a(n-1)

Source: https://oeis.org/A373698
Credit: Sudharsan Rajendiran

A373698: `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the smallest unused positive number that
shares a factor with the largest odd divisor of `a(n-1)`. The entry (Scott R. Shannon, Jun 2024)
conjectures, among other (non-precise) observations on lines of concentration, that the primes
appear in their natural order, and observes that when a prime `p > 3` is a term, it is immediately
preceded by the term `3p` and followed by the term `2p` (checked for the first 500000 terms);
it is conjectured that these behaviors hold for all `n`. We state both precise claims:
1. if `a(i) = p` and `a(j) = q` are primes with `p < q`, then `i < j`;
2. if `a(n) = p` is a prime `p > 3` (with `n ≥ 1`), then `a(n-1) = 3p` and `a(n+1) = 2p`.

Conventions: offset 1. `terms k` is the list `a(k+3), ..., a(2), a(1)` (newest first), and the
next term is `sInf` of the admissible numbers. The largest odd divisor of `x` is
`x / 2 ^ x.factorization 2`; sharing a factor means `gcd > 1`. The admissible set is nonempty
whenever the previous term is not a power of 2, which holds for all terms after `a(2)` (the entry
notes that no power of 2 other than 2 is a term); `a 0 = 0` is junk.
-/

namespace OMA.S_oeis_a373698

/-- The largest odd divisor of `x`. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2

/-- The next term after the list `L` (newest first). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (oddPart (L.headD 0)) ≠ 1}

/-- `terms k = [a(k+3), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A373698(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n ≤ 3 then n else (terms (n - 3)).headD 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) ∧
    (∀ n : ℕ, 1 ≤ n → (a n).Prime → 3 < a n → a (n - 1) = 3 * a n ∧ a (n + 1) = 2 * a n) := by
  sorry

end OMA.S_oeis_a373698
