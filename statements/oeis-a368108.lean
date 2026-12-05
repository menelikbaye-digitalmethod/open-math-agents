import Mathlib

/-!
# OEIS A368108: least novel multiples of primes missing from the previous term

Source: https://oeis.org/A368108
Credit: Sudharsan Rajendiran

A368108: `a(1), a(2), a(3) = 1, 2, 3`. For `n > 3`, `a(n)` is the smallest of the least novel
multiples of all primes which divide an earlier term but do not divide `a(n-1)`. If the prime
divisors of all prior terms also divide `a(n-1)`, `a(n)` is the least novel multiple of the
smallest prime which does not divide `a(n-1)`. David James Sycamore conjectured (Dec 2023) that it
is a permutation of the positive integers with the primes in order. We state: `a` is injective on
the positive indices, every positive integer occurs, and if primes `a(i) < a(j)` then `i < j`.

Conventions: the least novel multiple of `p` (given the earlier terms `l`) is the least positive
multiple of `p` not in `l`. The primes dividing an earlier term are all `≤` the sum of the terms,
so they form a finite set. `tab k` is the list of the first `k + 3` terms, built by structural
recursion, and `a n` (for `n ≥ 1`) is its entry at position `n - 1`.
-/

namespace OMA.S_oeis_a368108

/-- The least novel multiple of `p`: the least positive multiple of `p` not in `l`. -/
noncomputable def lnm (l : List ℕ) (p : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ l}

/-- The primes dividing a term of `l` but not the last term `x`. -/
def missing (l : List ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range (l.sum + 1)).filter (fun p => p.Prime ∧ (∃ t ∈ l, p ∣ t) ∧ ¬ p ∣ x)

/-- The next term after the list `l` of earlier terms. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if h : (missing l (l.getLastD 0)).Nonempty then (missing l (l.getLastD 0)).inf' h (lnm l)
  else lnm l (sInf {p : ℕ | p.Prime ∧ ¬ p ∣ l.getLastD 0})

/-- The first `k + 3` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => tab k ++ [next (tab k)]

/-- A368108(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (tab n).getD (n - 1) 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) := by
  sorry

end OMA.S_oeis_a368108
