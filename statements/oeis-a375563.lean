import Mathlib

/-!
# OEIS A375563: switching between a common factor and coprimality

Source: https://oeis.org/A375563 (Scott R. Shannon, Aug 19 2024).
OEIS data and text: OEIS Foundation, CC BY-SA 4.0.
Formalization: @Ciphore, using Codex.

The sequence starts at 1. Each subsequent term is the smallest unused positive
integer sharing a factor greater than 1 with the preceding term if that term is
prime, and coprime to it otherwise. The entry conjectures that this is a
permutation of the positive integers.

We shift the source offset from 1 to 0: a 0 is the original a(1). Sharing a
factor greater than 1 means the negation of Nat.Coprime. The minimum tests the
entire earlier history. The conclusion includes existence of a sequence obeying
the rule and says that every such sequence is injective with range exactly the
positive integers. The separate observed order of the prime terms and fixed-point
claims are not part of this target.
-/

namespace OMA.S_oeis_a375563

/-- The condition for a new value to follow the previous term. -/
def Compatible (prev m : ℕ) : Prop :=
  if prev.Prime then ¬ Nat.Coprime prev m else Nat.Coprime prev m

instance (prev m : ℕ) : Decidable (Compatible prev m) := by
  unfold Compatible
  infer_instance

/-- The exact least-unused rule, with the original first term placed at index zero. -/
def IsA375563 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ Compatible (a n) m} (a (n + 1))

/-- The greedy sequence exists and is a permutation of the positive integers. -/
theorem main :
    (∃ a : ℕ → ℕ, IsA375563 a) ∧
    ∀ a : ℕ → ℕ, IsA375563 a → Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  sorry

end OMA.S_oeis_a375563
