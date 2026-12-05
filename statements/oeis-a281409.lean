import Mathlib

/-!
# OEIS A281409: Greedy divisibility triples and eventual linearity

Source: https://oeis.org/A281409

At each step take the least unused positive integer such that the
newly completed triple has a term dividing the sum of the other two.
The listed exceptions have seeds 1, 2, 3, 4, 6, and 9.
-/

namespace OMA.S_oeis_a281409

def DivisibilityTriple (a b c : ℕ) : Prop :=
  a ∣ b + c ∨ b ∣ a + c ∨ c ∣ a + b

def Admissible (a : ℕ → ℕ) (i x : ℕ) : Prop :=
  0 < x ∧ (∀ j < i, a j ≠ x) ∧
    (2 ≤ i → DivisibilityTriple (a (i - 2)) (a (i - 1)) x)

def Greedy (a : ℕ → ℕ) (seed : ℕ) : Prop :=
  a 0 = seed ∧ ∀ i : ℕ, 0 < i → IsLeast {x | Admissible a i x} (a i)

theorem main :
    ∀ seed : ℕ, 0 < seed → seed ∉ ({1, 2, 3, 4, 6, 9} : Finset ℕ) →
      ∃ a : ℕ → ℕ, Greedy a seed ∧
        ¬ ∃ start increment : ℕ, ∀ i ≥ start, a (i + 1) = a i + increment := by
  sorry

end OMA.S_oeis_a281409

