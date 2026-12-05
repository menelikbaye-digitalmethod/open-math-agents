import Mathlib

/-!
# Kernels of the real-valued irreducible characters of a 2-group

Source: https://mathoverflow.net/questions/414333
Credit: Sudharsan Rajendiran

For a finite 2-group `P` let `K` be the intersection of the kernels of the real-valued
irreducible complex characters of `P`. The asker asks: if the center of `P` is elementary
abelian, is `K` abelian? A GAP computation confirms this for all `|P| ≤ 256`, and we state
the affirmative answer.

Conventions: irreducible complex characters are the characters of simple objects of
`FDRep ℂ P`; such a character is real-valued if all its values have zero imaginary part.
The kernel of the character of `V` is the kernel of the representation `V.ρ`, so
`g ∈ K` means `V.ρ g = 1` for every simple `V` with real-valued character. The center is
elementary abelian means every central element `z` satisfies `z ^ 2 = 1`.
-/

namespace OMA.S_mo_414333

/-- The intersection of the kernels of the real-valued irreducible characters of `P`. -/
def realKernel (P : Type) [Group P] [Fintype P] : Set P :=
  {g | ∀ V : FDRep ℂ P, CategoryTheory.Simple V →
    (∀ h : P, (V.character h).im = 0) → V.ρ g = 1}

theorem main :
    ∀ (P : Type) [Group P] [Fintype P], IsPGroup 2 P →
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) →
      ∀ x ∈ realKernel P, ∀ y ∈ realKernel P, x * y = y * x := by
  sorry

end OMA.S_mo_414333
