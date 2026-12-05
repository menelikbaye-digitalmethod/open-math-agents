import Mathlib

/-!
# Maximizing the number of sets under a strict union-size bound

Source: https://mathoverflow.net/questions/307576

Enumerate the small subsets of the ground set and, for each, take every indexed
set it contains. An optimal choice occurs in this enumeration. The second
claim gives a clique reduction using only two-element input sets.
-/

namespace OMA.S_mo_307576

open Finset

def containedIndices {n m : ℕ} (S : Fin m → Finset (Fin n)) (u : Finset (Fin n)) :
    Finset (Fin m) :=
  univ.filter fun i => S i ⊆ u

theorem main :
    (∀ (n m b : ℕ) (S : Fin m → Finset (Fin n)), 0 < b →
      ∃ u : Finset (Fin n), u.card < b ∧
        ((containedIndices S u).biUnion S).card < b ∧
        ∀ T : Finset (Fin m), (T.biUnion S).card < b →
          T.card ≤ (containedIndices S u).card) ∧
    (∀ (n k : ℕ) (E : Finset (Finset (Fin n))),
      k ≤ n → (∀ e ∈ E, e.card = 2) →
      ((∃ C : Finset (Fin n), C.card = k ∧ C.powersetCard 2 ⊆ E) ↔
        ∃ F ⊆ E, k.choose 2 ≤ F.card ∧ (F.biUnion id).card < k + 1)) := by
  sorry

end OMA.S_mo_307576
