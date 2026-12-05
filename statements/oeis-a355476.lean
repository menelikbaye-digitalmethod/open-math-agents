import Mathlib

/-!
# OEIS A355476: divisor-count / multiplicity sequence

Source: https://oeis.org/A355476
Credit: Sudharsan Rajendiran

A355476 (offset 1): `a(1) = 1`. If `a(n)` is a novel term, `a(n+1) = d(a(n))`, the number of
divisors of `a(n)`. If `a(n)` has been seen `k > 1` times (counting `a(n)` itself among
`a(1), ..., a(n)`), then `a(n+1) = k * a(n)`. This follows the Mathematica program of the entry:
`1, 1, 2, 2, 4, 3, 2, 6, 4, 8, 4, 12, ...`.

Conjectures stated in the entry:
(i) every integer `> 1` appears infinitely many times;
(ii) the first occurrences of primes appear in natural order (if a prime `q` occurs, every prime
`p < q` occurs earlier), and the first occurrence of every odd prime `p`, say at index `n`, follows
`a(n-1) = 2^(p-1)`.
We state both as a conjunction.

Conventions: `terms k` is the list of the first `k + 1` terms, newest first. Indices `n ≥ 1`;
`a 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a355476

/-- The next term after the list `l` of earlier terms (newest first). -/
def next (l : List ℕ) : ℕ :=
  match l with
  | [] => 1
  | x :: _ => if l.count x = 1 then x.divisors.card else l.count x * x

/-- `terms k` is the list `[a(k+1), a(k), ..., a(1)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A355476(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main :
    (∀ m : ℕ, 2 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) ∧
    (∀ p q j : ℕ, p.Prime → q.Prime → p < q → 1 ≤ j → a j = q →
      ∃ i, 1 ≤ i ∧ i < j ∧ a i = p) ∧
    (∀ p n : ℕ, p.Prime → p ≠ 2 → 1 ≤ n → a n = p → (∀ i, 1 ≤ i → i < n → a i ≠ p) →
      a (n - 1) = 2 ^ (p - 1)) := by
  sorry

end OMA.S_oeis_a355476
