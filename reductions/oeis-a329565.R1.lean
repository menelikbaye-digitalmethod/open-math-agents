import OMAStatements.S_oeis_a329565
import Mathlib

/-!
# Reduction for OEIS A329565

The target says: the lexicographically earliest good sequence is surjective.

The difficulty splits into two independent ingredients:

* `H1` (existence): some good sequence exists. By the analysis in the agent note, this needs
  infinitely many prime pairs with a fixed even gap (bounded prime gaps, Zhang/Maynard); it is the
  only place where the arithmetic of primes enters.
* `H2` (surjectivity of the earliest): assuming a good sequence exists at all, the
  lexicographically earliest good sequence runs through every nonnegative integer. This is the
  combinatorial/dynamical core of Hasler's conjecture.

`main` combines them into the target with no extra input.
-/

open OMA.S_oeis_a329565

namespace OMA.R_oeis_a329565_R1

/-- There exists at least one good sequence (needs fixed even prime gaps). -/
def H1 : Prop := ∃ a : ℕ → ℕ, Good a

/-- Conditional on existence of a good sequence, the lexicographically earliest good sequence
is surjective onto `ℕ`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∃ b : ℕ → ℕ, Good b) → IsEarliest a → Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329565.main := by
  intro h1 h2 a ha
  exact h2 a h1 ha

end OMA.R_oeis_a329565_R1
