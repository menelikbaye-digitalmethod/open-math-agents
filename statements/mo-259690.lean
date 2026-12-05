import Mathlib

/-!
# Semistability of tensor products under automorphisms of tensored vector spaces

Source: https://mathoverflow.net/questions/259690 (Will Sawin, 2017-01-15; CC BY-SA).
Credit: @Toolbloxindex

The question assumes that each of two three-factor tensors is semistable for its own product of special linear groups. "Is $x \otimes y \in A \otimes B \otimes C \otimes D \otimes E \otimes F$ also necessarily semistable with respect to the natural action of $\text{SL}(A \otimes D) \times \text{SL}(B \otimes E) \times \text{SL}(C \otimes F)$?"

Conventions: The base field is arbitrary and the special linear groups act on finite-dimensional vector spaces, including dimension zero. All tensor products are over the base field and are right-associated within each triple. Mathlib's tensor product equivalences pair the factors in the order `(A ⊗ D), (B ⊗ E), (C ⊗ F)`. Semistability is geometric GIT semistability. The coordinates in Mathlib's tensor product of finite bases are extended to the algebraic closure, where the natural action is given by the Kronecker product of the three special linear matrices. A semistable tensor admits a homogeneous invariant multivariate polynomial of strictly positive natural-number degree that is nonzero at its coordinates.

Not stated here: Semistability under the six separate special linear groups, the discussion of one-parameter subgroups and special cases, and the asymptotic slice-rank question.
-/

namespace OMA.S_mo_259690

open scoped TensorProduct

/-- The natural action of three special linear matrices on tensor product coordinates. -/
def actOnCoordinates {L : Type*} [Field L] {I J H : Type*}
    [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [DecidableEq J] [DecidableEq H]
    (g₁ : Matrix.SpecialLinearGroup I L) (g₂ : Matrix.SpecialLinearGroup J L)
    (g₃ : Matrix.SpecialLinearGroup H L) (v : I × J × H → L) : I × J × H → L :=
  (Matrix.kronecker (g₁ : Matrix I I L)
    (Matrix.kronecker (g₂ : Matrix J J L) (g₃ : Matrix H H L))).mulVec v

/-- Geometric semistability for the product of the special linear groups of the three factors. -/
noncomputable def Semistable {K : Type*} [Field K] {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C]
    [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C]
    (t : A ⊗[K] (B ⊗[K] C)) : Prop :=
  let I := Fin (Module.finrank K A)
  let J := Fin (Module.finrank K B)
  let H := Fin (Module.finrank K C)
  let b := (Module.finBasis K A).tensorProduct
    ((Module.finBasis K B).tensorProduct (Module.finBasis K C))
  let v : I × J × H → AlgebraicClosure K := fun i =>
    algebraMap K (AlgebraicClosure K) (b.repr t i)
  ∃ (d : ℕ) (p : MvPolynomial (I × J × H) (AlgebraicClosure K)),
    0 < d ∧ p.IsHomogeneous d ∧ MvPolynomial.eval v p ≠ 0 ∧
      ∀ (g₁ : Matrix.SpecialLinearGroup I (AlgebraicClosure K))
        (g₂ : Matrix.SpecialLinearGroup J (AlgebraicClosure K))
        (g₃ : Matrix.SpecialLinearGroup H (AlgebraicClosure K))
        (w : I × J × H → AlgebraicClosure K),
        MvPolynomial.eval (actOnCoordinates g₁ g₂ g₃ w) p = MvPolynomial.eval w p

/-- The pure tensor of the two input tensors with corresponding factors grouped together. -/
def pairedTensorProduct {K : Type*} [Field K] {A B C D E F : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [Module K A] [Module K B] [Module K C] [Module K D] [Module K E] [Module K F]
    (x : A ⊗[K] (B ⊗[K] C)) (y : D ⊗[K] (E ⊗[K] F)) :
    (A ⊗[K] D) ⊗[K] ((B ⊗[K] E) ⊗[K] (C ⊗[K] F)) :=
  let first := TensorProduct.tensorTensorTensorComm K A (B ⊗[K] C) D (E ⊗[K] F)
  let remaining := TensorProduct.congr (LinearEquiv.refl K (A ⊗[K] D))
    (TensorProduct.tensorTensorTensorComm K B C E F)
  remaining (first (x ⊗ₜ[K] y))

theorem main :
    ∀ (K : Type*) [Field K] (A B C D E F : Type*)
      [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
      [Module K A] [Module K B] [Module K C] [Module K D] [Module K E] [Module K F]
      [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C]
      [FiniteDimensional K D] [FiniteDimensional K E] [FiniteDimensional K F]
      (x : A ⊗[K] (B ⊗[K] C)) (y : D ⊗[K] (E ⊗[K] F)),
      (Semistable x → Semistable y → Semistable (pairedTensorProduct x y)) := by
  sorry

end OMA.S_mo_259690
