import Mathlib

/-!
# Regular semisimple elements in open linear groups

Source: https://mathoverflow.net/questions/419060

Any neighborhood of the identity in the matrix group contains a split regular
semisimple element. This supplies a criterion for linear groups over finite
extensions of ℚₚ: every open subgroup has such an element. Conversely, duplicating
a positive-size diagonal block makes the characteristic polynomial a square,
so every element of a repeated-block subgroup fails to be regular semisimple.
-/

namespace OMA.S_mo_419060

open Matrix

theorem main :
    (∀ (K : Type) [NontriviallyNormedField K] [CharZero K] (n : ℕ)
      (U : Set (Matrix (Fin n) (Fin n) K)), IsOpen U → 1 ∈ U →
      ∃ d : Fin n → K, diagonal d ∈ U ∧ (diagonal d).det ≠ 0 ∧
        (diagonal d).charpoly.Separable) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) K,
      ¬ (fromBlocks A 0 0 A).charpoly.Separable) := by
  sorry

end OMA.S_mo_419060
