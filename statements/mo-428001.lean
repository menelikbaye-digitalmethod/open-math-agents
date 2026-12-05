import Mathlib

/-! # The solid hull and weak*-closure in Banach lattices
https://mathoverflow.net/questions/428001

Finite dimensionality is a sufficient hypothesis. The right hand side is
expressed using the lattice operations on the canonical copy of `E` in the
bidual; in finite dimension this copy is the entire bidual.
-/
namespace OMA.S_mo_428001

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def J (x : E) : WeakDual ℝ (StrongDual ℝ E) :=
  WeakDual.toStrongDual.symm (NormedSpace.inclusionInDoubleDual ℝ E x)

def sol [Lattice E] (A : Set E) : Set E := {x | ∃ y ∈ A, |x| ≤ |y|}

variable [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem main : ∀ (A : Set E), Bornology.IsBounded A →
    closure (J '' sol A) ⊆ J '' sol (J ⁻¹' closure (J '' A)) := by sorry

end OMA.S_mo_428001
