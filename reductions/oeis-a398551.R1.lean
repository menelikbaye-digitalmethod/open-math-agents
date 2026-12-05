import OMAStatements.S_oeis_a398551

/-!
# Reduction oeis-a398551.R1 of A398551

The target has a finite first conjunct (628 is not a sum of two isolated primes)
and an infinite second conjunct (every larger even number is such a sum).  The
finite conjunct is a bounded computation over p ≤ 628; the infinite part is the
additive conjecture about isolated primes.
-/

namespace OMA.R_oeis_a398551_R1

open OMA.S_oeis_a398551

/-- The finite part: 628 is not a sum of two isolated primes. -/
def H1 : Prop :=
  ¬ ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = 628

/-- The infinite part: every even number above 628 is a sum of two isolated primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 628 < n → Even n →
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398551.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a398551_R1
