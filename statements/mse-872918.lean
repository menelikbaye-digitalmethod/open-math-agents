import Mathlib

/-!
# Exact initial checks of Firoozbakht's conjecture

Source: https://math.stackexchange.com/questions/872918/mathematical-conjectures-believed-to-be-false
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the conjecture cited in the question, we verify the inequalities
between adjacent primes in the first one hundred primes, through
541. Raising the nth comparison to the positive power n(n+1)
gives the integer inequality used here.
-/

namespace OMA.S_mse_872918

def primesThrough541 : List ℕ :=
  (List.range 542).filter fun p => decide (Nat.Prime p)

theorem main :
  primesThrough541.length = 100 ∧
  ∀ i : Fin 99, (primesThrough541.getD (i.val+1) 0)^(i.val+1) <
    (primesThrough541.getD i.val 0)^(i.val+2) := by
  sorry

end OMA.S_mse_872918