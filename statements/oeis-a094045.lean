import Mathlib

/-!
# OEIS A094045: Coverage by an alternating prime-concatenation sequence

Source: https://oeis.org/A094045

The concatenation is the preceding term followed by the new term.
The initial term is 1. Sequence positions alternate between nonprime
and prime values, as in the source's example.

We read the coverage claim on the possible decimal suffixes, as in
the companion A094044. Every positive suffix is coprime to 10, since
each concatenation is a prime larger than 5.
-/

namespace OMA.S_oeis_a094045

def concatenate (x y : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 y).length + y

def Eligible (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧ (x.Prime ↔ Even n) ∧
    (concatenate (a n) x).Prime

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n, IsLeast {x | Eligible a n x} (a (n + 1))) ∧
      ∀ x : ℕ, 0 < x → (x ∈ Set.range a ↔ x.Coprime 10) := by
  sorry

end OMA.S_oeis_a094045
