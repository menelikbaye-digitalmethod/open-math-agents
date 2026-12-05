import Mathlib

/-!
# OEIS A282901: An inversion bound for odd labeled chip-firing

Sources: https://oeis.org/A282901 and https://arxiv.org/abs/1612.06816

Start with 2n + 1 distinctly labeled chips at position 0. Firing two chips
at the same position moves the lower label one step left and the higher
label one step right. A stabilization has pairwise distinct positions.
The conjecture bounds the number of inversions in the left-to-right order
of every reachable stabilization by n.
-/

namespace OMA.S_oeis_a282901

def Fires {m : ℕ} (a b : Fin m → ℤ) : Prop :=
  ∃ i j : Fin m, i < j ∧ a i = a j ∧ b i = a i - 1 ∧ b j = a j + 1 ∧
    ∀ k : Fin m, k ≠ i → k ≠ j → b k = a k

def inversionCount {m : ℕ} (a : Fin m → ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
    ij.1 < ij.2 ∧ a ij.2 < a ij.1).card

theorem main : ∀ n : ℕ, ∀ a : Fin (2 * n + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) a →
    Function.Injective a → inversionCount a ≤ n := by
  sorry

end OMA.S_oeis_a282901
