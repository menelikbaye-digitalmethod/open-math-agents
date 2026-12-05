import Mathlib

/-!
# Equivalence classes induced on binary strings by set of permutations

Source: https://mathoverflow.net/questions/73004
Credit: @marcusbuffett
-/

namespace OMA.S_mo_73004

open scoped BigOperators

/-- A function on strings is invariant under the listed permutations of coordinates. -/
def Invariant {n : ℕ} (perms : Set (Equiv.Perm (Fin n)))
    (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ p ∈ perms, ∀ s, f (s ∘ p) = f s

/-- The listed symmetries alone leave the fibers of the function undetermined.
Even if the function is given, an explicit list with one entry for each fiber
can require an entry for every string in the worst case. -/
theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (perms : Set (Equiv.Perm (Fin n))),
      ∃ f g : (Fin n → Bool) → ℝ,
        Invariant perms f ∧ Invariant perms g ∧
        ∃ s t : Fin n → Bool, f s = f t ∧ g s ≠ g t) ∧
    (∀ n : ℕ, ∃ f : (Fin n → Bool) → ℝ,
      Invariant {1} f ∧
      ∀ reps : Finset (Fin n → Bool),
        (∀ s, ∃ t ∈ reps, f t = f s) → reps.card = 2 ^ n) := by
  sorry

end OMA.S_mo_73004
