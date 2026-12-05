import Mathlib

/-!
# OEIS A370740: a primorial-radical greedy sequence

Source: https://oeis.org/A370740
Credit: Sudharsan Rajendiran

A370740: `a(1) = 1`; thereafter `a(n)` is the least novel `k` such that `rad(k * a(n-1))`
(A007947) is the smallest primorial (A002110) which is not already a term.

The entry conjectures that the sequence is a permutation of the positive integers, with
primorials, primes and prime powers in natural order.

Conventions: primorials are the numbers `primorial m` (product of the primes `≤ m`), including
`1 = primorial 0`; `1 = a(1)` is the first term anyway. `rad x` is the product of the distinct prime
factors of `x`. `terms k = [a(1), ..., a(k+1)]` in index order and `a n` (offset 1) is its
`n`-th entry. In natural order means: if `i < j` and both `a i`, `a j` are of the given kind, then
`a i < a j`. For prime powers this is read per prime (for each prime `p`, the powers `p^e`, `e ≥ 1`,
appear in increasing order): read over all prime powers together it is false by the data
(`a(9) = 9` comes before `a(12) = 8`).
-/

namespace OMA.S_oeis_a370740

/-- The radical of `x` (A007947): the product of its distinct prime factors. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

/-- `x` is a primorial (A002110). -/
def IsPrimorial (x : ℕ) : Prop := ∃ m : ℕ, x = primorial m

/-- The next term after the prefix `L = [a(1), ..., a(n-1)]`: the least positive `k ∉ L` such that
`rad (k * a(n-1))` is the smallest primorial not in `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ L ∧
    rad (k * L.getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}}

/-- `terms k = [a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A370740(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → IsPrimorial (a i) → IsPrimorial (a j) → a i < a j) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j) ∧
    (∀ p : ℕ, p.Prime → ∀ i j e f : ℕ, 1 ≤ i → i < j → 1 ≤ e → 1 ≤ f →
      a i = p ^ e → a j = p ^ f → a i < a j) := by
  sorry

end OMA.S_oeis_a370740
