import Mathlib

/-!
# OEIS A394543: First starters for an iteration reach powers of two

Source: https://oeis.org/A394543
First starters: https://oeis.org/A362684
Stopping times: https://oeis.org/A362681

The source excludes both one and the number itself from its proper-factor
sum. The update at positive x is 4x+1 minus the sum of divisors of 2x.
Send any nonpositive result to an absorbing zero. This keeps the first
time at or below two and cannot create a later hit on a power of two.
-/

namespace OMA.S_oeis_a394543

def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4 * x + 1 - (2 * x).divisors.sum id

def HasLifetime (x time : ℕ) : Prop :=
  0 < x ∧ IsLeast {t : ℕ | (step^[t]) x ≤ 2} time

theorem main :
    ∀ time x : ℕ, IsLeast {n | HasLifetime n time} x →
      ∃ t k : ℕ, (step^[t]) x = 2 ^ k := by
  sorry

end OMA.S_oeis_a394543

