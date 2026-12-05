import Mathlib

/-!
# OEIS A338444: lexicographically earliest squarefree sequence with all prime-multiple runs of length 2

Source: https://oeis.org/A338444
Credit: @max-otc

Conjecture: the sequence is a permutation of the squarefree numbers (A005117).
Conventions: indices start at 1 (offset 1). A valid sequence consists of distinct squarefree terms. For every prime p, every maximal run of consecutive multiples of p has length exactly 2, so infinite runs are also excluded. The sequence is the lexicographically least valid one.
The statement says: any lexicographically least valid sequence takes exactly the squarefree numbers as values (distinctness is already part of validity).
Not stated here: existence of the lexicographically least sequence (the statement is vacuous if none exists).
-/

namespace OMA.S_oeis_a338444

/-- A sequence (indexed from 1) of distinct squarefree numbers such that for every prime p,
every maximal run of consecutive multiples of p has length exactly 2. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → Squarefree (a n)) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → a m ≠ a n) ∧
  (∀ p, p.Prime → ∀ N, ∃ n ≥ N, ¬ p ∣ a n) ∧
  (∀ p, p.Prime → ∀ s l, 1 ≤ s → 1 ≤ l →
    (∀ i, i < l → p ∣ a (s + i)) →
    (s = 1 ∨ ¬ p ∣ a (s - 1)) →
    ¬ p ∣ a (s + l) → l = 2)

/-- `a` is valid and lexicographically least among valid sequences. -/
def LexLeast (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → (∀ n, 1 ≤ n → a n = b n) ∨
    ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

theorem main : ∀ a : ℕ → ℕ, LexLeast a → a '' Set.Ici 1 = {m : ℕ | Squarefree m} := by
  sorry

end OMA.S_oeis_a338444
