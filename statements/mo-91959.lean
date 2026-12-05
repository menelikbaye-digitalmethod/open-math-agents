import Mathlib

/-!
# Counting Selections of Entries such having an Extremal Permutation of length n^2+1

Source: https://mathoverflow.net/questions/91959
Credit: @zarnab222-dev

This states the case n = 2 of a lemma asserted in the question. A permutation s of length
n^2 + 1 is extremal if it has exactly one monotone (increasing or decreasing) subsequence of
length n + 1, and that subsequence is located at a set E of n + 1 positions. The question says:
I have proved that if 1 is in E_{n+1}, then 2 must be in E_{n+1} if E_{n+1} having an extremal
permutation. Stated here for n = 2: for every permutation s of the 5 positions, if s has exactly
one monotone subsequence of length 3 and its position set contains the first position, then it
contains the second position. Positions are Fin 5, so the first two positions are 0 and 1; a
subsequence is a strictly increasing map from Fin 3 to the positions.
-/

namespace OMA.S_mo_91959

/-- `f` picks positions in increasing order and `s` is monotone (strictly increasing or strictly
decreasing) along them. -/
def MonoAt {N k : ℕ} (s : Equiv.Perm (Fin N)) (f : Fin k → Fin N) : Prop :=
  (∀ a b, a < b → f a < f b) ∧
    ((∀ a b, a < b → s (f a) < s (f b)) ∨ (∀ a b, a < b → s (f b) < s (f a)))

theorem main : ∀ s : Equiv.Perm (Fin 5), ∀ f : Fin 3 → Fin 5,
    MonoAt s f → (∀ g : Fin 3 → Fin 5, MonoAt s g → g = f) →
    (∃ i, f i = 0) → ∃ i, f i = 1 := by
  sorry

end OMA.S_mo_91959
