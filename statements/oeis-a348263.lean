import Mathlib

namespace OMA.S_oeis_a348263

def magicSquares {K : Type} [Field K] (a : Fin 3 → Fin 3 → K) : Prop :=
  Function.Injective (fun ij : Fin 3 × Fin 3 => a ij.1 ij.2) ∧
  (∀ i j, ∃ x : K, a i j = x ^ 2) ∧
  ∃ s : K, (∀ i, ∑ j, a i j = s) ∧ (∀ j, ∑ i, a i j = s) ∧
    (∑ i, a i i) = s ∧ (∑ i, a i (2 - i)) = s

def parkerOrder (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K), Finite K ∧ Nat.card K = q ∧
    ¬ ∃ a : Fin 3 → Fin 3 → K, magicSquares a

/-- The historical assertion, quoted in the entry, of exactly seventeen
finite Parker fields, counted by order. -/
theorem main :
    ∃ orders : Finset ℕ, orders.card = 17 ∧ ∀ q : ℕ, q ∈ orders ↔ parkerOrder q := by
  sorry

end OMA.S_oeis_a348263
