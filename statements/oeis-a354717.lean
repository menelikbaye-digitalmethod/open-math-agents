import Mathlib

/-!
# OEIS A354717: permutation conjecture

Source: https://oeis.org/A354717

Credit: @max-otc

Claim: the lexicographically earliest infinite sequence of distinct positive integers such that every run of four consecutive terms has one term coprime to the other three, while those other three are pairwise non-coprime, exists and contains every positive integer (so it is a permutation of the positive integers).
Conventions: the sequence is indexed from 0 in Lean (Lean index n is OEIS index n+1). Lexicographic minimality is stated over all valid infinite sequences.
Not stated here: the open question about prime powers, and the remark about the order of primes.
-/

namespace OMA.S_oeis_a354717

/-- Every window of four consecutive terms has one term coprime to the other three,
and the other three are pairwise non-coprime. -/
def WindowOK (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i : Fin 4,
    (∀ j : Fin 4, j ≠ i → Nat.Coprime (a (n + i)) (a (n + j))) ∧
    (∀ j k : Fin 4, j ≠ i → k ≠ i → j ≠ k → ¬ Nat.Coprime (a (n + j)) (a (n + k)))

/-- Valid sequences: distinct positive integers with every four-window satisfying the condition. -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ n, WindowOK a n

/-- `a` is the lexicographically earliest valid sequence. -/
def LexLeast (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → b ≠ a →
    ∃ n, (∀ i < n, a i = b i) ∧ a n < b n

/-- The lexicographically earliest sequence exists and hits every positive integer. -/
theorem main : ∃ a : ℕ → ℕ, LexLeast a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a354717
