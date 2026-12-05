import Mathlib

/-!
# Reduced words in the Sanov subgroup of SL(2, ℤ)

Source: https://mathoverflow.net/questions/418964

The question asks how to compute, for an element `g` of the free group `⟨A, B⟩ ≤ SL(2, ℤ)` with
`A = [[1, 2], [0, 1]]` and `B = [[1, 0], [2, 1]]` (the ping-pong example), its reduced word in
`A^{±1}, B^{±1}`. The answer identifies this group as Sanov's subgroup. `main` states it: the map
from reduced words (the free group on two letters) to matrices is injective, so every element has
exactly one reduced word, and its image is exactly the set of integer matrices of determinant one
with `x₁₁ ≡ x₂₂ ≡ 1 (mod 4)` and `x₁₂ ≡ x₂₁ ≡ 0 (mod 2)`; the word is found by the Euclid-type
descent that multiplies by `A^{±1}` or `B^{±1}` to shrink the first column.
-/

open Matrix

namespace OMA.S_mo_418964

/-- The generator `A = [[1, 2], [0, 1]]` of the free group from the ping-pong example. -/
def A : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 2; 0, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The generator `B = [[1, 0], [2, 1]]`. -/
def B : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 2, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- A reduced word in the letters `A, A⁻¹, B, B⁻¹` (an element of the free group on two letters)
goes to the corresponding product of matrices. -/
noncomputable def wordMap : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift ![A, B]

/-- Sanov's congruence conditions: `x₁₁ ≡ x₂₂ ≡ 1 (mod 4)` and `x₁₂ ≡ x₂₁ ≡ 0 (mod 2)`. -/
def sanov : Set (SpecialLinearGroup (Fin 2) ℤ) :=
  {X | (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧ (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
    (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧ (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0}

theorem main : Function.Injective wordMap ∧ Set.range wordMap = sanov := by
  sorry

end OMA.S_mo_418964
