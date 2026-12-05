import Mathlib

/-!
# OEIS A080572 and critical sets in Latin squares

A080572 counts ordered pairs below the order whose bitwise AND is nonzero.
A063437 takes the largest size of a critical set over all Latin squares of that order.
The two sequences have common domain starting at order one.

Sources: https://oeis.org/A080572 and https://oeis.org/A063437
Credit: @peters
-/

namespace OMA.S_oeis_a080572

def bitAndCount (n : ℕ) : ℕ :=
  (((Finset.range n).product (Finset.range n)).filter fun p => (p.1 &&& p.2) ≠ 0).card

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) (Fin n)

def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i => L i j)

def Determines {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ M : Square n, IsLatin M → (∀ p ∈ C, M p.1 p.2 = L p.1 p.2) → M = L

def IsCritical {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  IsLatin L ∧ Determines L C ∧ ∀ D ⊂ C, ¬ Determines L D

theorem main : ∀ n : ℕ, 0 < n →
    ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ bitAndCount n ≤ C.card := by
  sorry

end OMA.S_oeis_a080572
