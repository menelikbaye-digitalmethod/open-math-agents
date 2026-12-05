import Mathlib

/-!
# OEIS A367742: Yellowstone-type sequence whose terms also share a factor with the index

Source: https://oeis.org/A367742
Credit: Sudharsan Rajendiran

A367742 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 3`, `a(n)` has a common factor with `a(n-2)` and with `n` but not with `a(n-1)`. Scott R.
Shannon (Nov 2023) notes that the sequence is conjectured to be a permutation of the positive
numbers. We state: `a` is injective on the positive indices and every positive integer occurs.

Conventions: sequences are `f : ℕ → ℕ` indexed from `1` (the value at `0` is fixed to `0`).
`Valid f` says `f` is such an infinite sequence. The lexicographically earliest one is
characterized term by term: `a(n)` is the least value `v` such that some valid sequence agrees
with `a` below `n` and takes the value `v` at `n` (this determines `a` uniquely by strong
induction; the entry asserts that the sequence is infinite, i.e. such extensions always exist).
We state the conjecture for every `a` with this property.
-/

namespace OMA.S_oeis_a367742

/-- `f` is an infinite sequence of distinct positive numbers (indexed from `1`) such that for
`n > 3`, `f n` has a common factor with `f (n-2)` and with `n` but not with `f (n-1)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j → i = j) ∧ (∀ n : ℕ, 1 ≤ n → 0 < f n) ∧
    ∀ n : ℕ, 3 < n →
      1 < Nat.gcd (f n) (f (n - 2)) ∧ 1 < Nat.gcd (f n) n ∧ Nat.gcd (f n) (f (n - 1)) = 1

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a367742
