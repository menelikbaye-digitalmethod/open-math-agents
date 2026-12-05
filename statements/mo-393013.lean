import Mathlib

/-!
# Central division algebras over Q with a skew-symmetric regular basis

Source: https://mathoverflow.net/questions/393013
Credit: @t1c1

The rational quaternions have a basis 1, i, j, ij whose elements other than 1 are represented by
skew-symmetric matrices in the regular representation. The asker asks for other central division
algebras over Q with this property, and whether any has even dimension over Q other than 4.
main answers the second question: no, every such algebra of even dimension has dimension 4.
Conventions: a central division algebra over Q is a division ring with a Q-algebra structure whose
center is Q (Algebra.IsCentral). The basis is indexed by Fin n, so the dimension is n, and it
contains 1 as the element b i0. The regular representation of a is the matrix of left
multiplication by a in the basis b, and a matrix M is skew-symmetric when its transpose is -M.
-/

namespace OMA.S_mo_393013

/-- The matrix of left multiplication by `a` in the basis `b`, that is, the left regular
representation of `a` written in that basis. -/
noncomputable def regMat {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ}
    (b : Module.Basis (Fin n) ℚ A) (a : A) : Matrix (Fin n) (Fin n) ℚ :=
  LinearMap.toMatrix b b (LinearMap.mulLeft ℚ a)

theorem main : ∀ (A : Type) [DivisionRing A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    (n : ℕ) (b : Module.Basis (Fin n) ℚ A) (i₀ : Fin n), b i₀ = 1 →
    (∀ i : Fin n, i ≠ i₀ → (regMat b (b i)).transpose = -regMat b (b i)) →
    Even n → n = 4 := by
  sorry

end OMA.S_mo_393013
