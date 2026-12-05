import Mathlib

/-!
# OEIS A397128: lexicographically earliest arrangement of A332785 with runs of length exactly 2

Source: https://oeis.org/A397128
Credit: @max-otc

Claim (conjecture): the sequence A397128 is a permutation of A332785 (the nonsquarefree, non-powerful positive integers).
Conventions: the sequence is 0-indexed in Lean (a 0 is the OEIS a(1) = 12). A valid sequence is injective with
all terms in A332785, and for every prime p each maximal run of consecutive terms divisible by p has length exactly 2.
The lexicographically least valid sequence is characterised directly. The conclusion says such a least sequence exists and its range is exactly A332785.
Not stated here: the remarks on blocks, coprimality and duplex blocks.
-/

namespace OMA.S_oeis_a397128

/-- A332785: positive, not squarefree, and not powerful. -/
def S (k : ℕ) : Prop :=
  0 < k ∧ ¬ Squarefree k ∧ ¬ (∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k)

/-- Valid sequences: injective, terms in S, and every maximal run of multiples of a prime has length exactly 2. -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, S (a n)) ∧
  ∀ p : ℕ, p.Prime → ∀ n, p ∣ a n → (n = 0 ∨ ¬ p ∣ a (n - 1)) →
    p ∣ a (n + 1) ∧ ¬ p ∣ a (n + 2)

/-- `a` is the lexicographically least valid sequence. -/
def IsLexLeast (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → b = a ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main : ∃ a : ℕ → ℕ, IsLexLeast a ∧ Set.range a = {k | S k} := by
  sorry

end OMA.S_oeis_a397128
