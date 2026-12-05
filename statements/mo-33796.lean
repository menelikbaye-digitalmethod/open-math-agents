import Mathlib

/-!
# Counting feasible schedules when all deadlines agree

Source: https://mathoverflow.net/questions/33796
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize the common-deadline case of the scheduling count in the
question. A permutation is feasible when each inclusive prefix completes
by the common deadline. There are n! feasible permutations if the total
processing time meets that deadline, and zero otherwise.
-/

namespace OMA.S_mo_33796

def feasible {n : ℕ} (p : Fin n → ℕ) (D : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, ∑ i ∈ Finset.Iic k, p (π i) ≤ D

theorem main : ∀ (n : ℕ) (p : Fin n → ℕ) (D : ℕ),
    Nat.card {π : Equiv.Perm (Fin n) // feasible p D π} =
      if (∑ i, p i) ≤ D then n.factorial else 0 := by
  sorry

end OMA.S_mo_33796