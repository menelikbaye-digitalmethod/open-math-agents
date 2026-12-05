import Mathlib

/-!
# OEIS A362631: least novel multiple of the greatest prime of a(n-2) not dividing a(n-1)

Source: https://oeis.org/A362631
Credit: Sudharsan Rajendiran

A362631 is the lexicographically earliest infinite sequence of distinct positive integers with
`a(n) = n` for `n ≤ 3`, and for `n > 3`, `a(n)` is the least novel multiple of the greatest prime
divisor of `a(n-2)` which does not divide `a(n-1)`; if there is no prime divisor of `a(n-2)` which
does not divide `a(n-1)`, then `a(n)` is the least unused positive integer. It is conjectured in the
entry (David James Sycamore and Michael De Vlieger) that the sequence is a permutation of the
positive integers with the primes in order.

Conventions: offset 1; `a 0 = 0` is junk. The rule is greedy (every step is always possible, since
there are infinitely many unused multiples of any prime), so the sequence is built step by step:
`terms k` is the list `[a(k+3), ..., a(2), a(1)]` (newest first). Here `p` is the greatest element
of the set of primes dividing `a(n-2)` but not `a(n-1)` (this reading reproduces the data).
We state: every positive integer occurs, and primes occur in increasing order (if `a i` and
`a j` are primes with `a i < a j` then `i < j`). Distinctness holds by construction.
-/

namespace OMA.S_oeis_a362631

/-- The next term after the list `L = [a(n-1), a(n-2), ...]` (newest first). -/
noncomputable def next (L : List ℕ) : ℕ :=
  match L with
  | x :: y :: _ =>
    if h : (y.primeFactors.filter fun p => ¬ p ∣ x).Nonempty then
      sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ (y.primeFactors.filter fun p => ¬ p ∣ x).max' h ∣ m}
    else
      sInf {m : ℕ | 0 < m ∧ m ∉ L}
  | _ => 0

/-- `terms k = [a(k+3), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A362631(n) for `n ≥ 1` (`a 0 = 0` is junk). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n ≤ 3 then n else (terms (n - 3)).headD 0

/-- Conjecture: every positive integer occurs, and the primes occur in increasing order. -/
theorem main :
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m) ∧
    (∀ i j : ℕ, 0 < i → 0 < j → (a i).Prime → (a j).Prime → a i < a j → i < j) := by
  sorry

end OMA.S_oeis_a362631
