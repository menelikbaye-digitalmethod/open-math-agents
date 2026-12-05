import Mathlib

/-!
# Two cyclic intervals in the combinatorial sieve

Source: https://math.stackexchange.com/questions/4013811
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the question's two cyclic examples. With the primes 5 and 7,
every interval of length 14 has a survivor. With 5, 7, and 11, every
interval of length 22 has a survivor. It suffices in each case to check
the starting residues modulo the product of the specified primes.
-/

namespace OMA.S_mse_4013811

def survivors (ps : List ℕ) (x : ℕ) : Bool :=
  ps.all fun p =>
    let m := (p+1)/6
    decide (x % p ≠ m ∧ x % p ≠ p-m)

theorem main :
    (∀ start : Fin 35, ∃ offset : Fin 14, survivors [5,7] (start.val + offset.val)) ∧
    (∀ start : Fin 385, ∃ offset : Fin 22, survivors [5,7,11] (start.val + offset.val)) := by
  sorry

end OMA.S_mse_4013811