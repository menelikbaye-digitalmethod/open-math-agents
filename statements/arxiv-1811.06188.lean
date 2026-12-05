import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Cast.Lemmas

namespace OMA.S_arxiv_1811_06188

/-- Artin relations for affine type A on n + 2 cyclically indexed generators.
For two generators the Coxeter exponent is infinite. -/
def affineRelations (n : ℕ) : Set (FreeGroup (Fin (n + 2))) :=
  {w | ∃ i j : Fin (n + 2),
    let x := FreeGroup.of i
    let y := FreeGroup.of j
    (n ≠ 0 ∧ (i + 1 = j ∨ j + 1 = i) ∧ w = (x * y * x) * (y * x * y)⁻¹) ∨
    (i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i ∧ w = (x * y) * (y * x)⁻¹)}

abbrev AffineBraid (n : ℕ) := PresentedGroup (affineRelations n)

abbrev CylindricalBraid (n : ℕ) (τ : MulAut (AffineBraid n)) :=
  SemidirectProduct (AffineBraid n) (Multiplicative ℤ) (zpowersHom _ τ)

def crossing {n : ℕ} (τ : MulAut (AffineBraid n)) (i : Fin (n + 2)) :
    CylindricalBraid n τ :=
  SemidirectProduct.inl (PresentedGroup.of i : AffineBraid n)

def seam {n : ℕ} (τ : MulAut (AffineBraid n)) : CylindricalBraid n τ :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The braid y for the strand numbered i + 1, using the word of Equation 2.10. -/
def strandWinding {n : ℕ} (τ : MulAut (AffineBraid n)) (i : Fin (n + 2)) :
    CylindricalBraid n τ :=
  let labels := (List.finRange (n + 2)).reverse
  let before := (labels.filter fun j => 0 < j.val ∧ j.val ≤ i.val).map
    fun j => (crossing τ j)⁻¹
  let after := (labels.filter fun j => i.val < j.val).map (crossing τ)
  before.prod * seam τ * after.prod

def translation {n : ℕ} (τ : MulAut (AffineBraid n)) (weight : Fin (n + 2) → ℤ) :
    CylindricalBraid n τ :=
  (List.ofFn fun i => strandWinding τ i ^ weight i).prod

/-- Proposition 2.11. A cylindrical translation lies in the affine braid subgroup
exactly when its weight lies in the root lattice. The braid group in the paper uses
the cyclic diagram rotation for τ. The criterion holds for every τ. -/
theorem main : ∀ (n : ℕ) (τ : MulAut (AffineBraid n)) (weight : Fin (n + 2) → ℤ),
    translation τ weight ∈
      (SemidirectProduct.inl : AffineBraid n →* CylindricalBraid n τ).range ↔
    (∑ i, weight i) = 0 := by sorry

end OMA.S_arxiv_1811_06188
