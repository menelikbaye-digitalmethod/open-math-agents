import Mathlib

/-!
# Separability for a quotient by several univariate relations

Source: https://mathoverflow.net/questions/275736

For a commutative ring A, set B = A[T]/(h₁, …, hₙ). Separability of this
ring extension means that the multiplication map B ⊗[A] B → B has
a bimodule section. The criterion is that the derivatives evaluated
at the class of T generate the unit ideal in B.
-/

open scoped TensorProduct

namespace OMA.S_mo_275736

noncomputable def relations {A : Type*} [CommRing A] {n : ℕ} (h : Fin n → Polynomial A) :
    Ideal (Polynomial A) :=
  Ideal.span (Set.range h)

theorem main : ∀ (A : Type) [CommRing A] (n : ℕ) (h : Fin n → Polynomial A),
    let B := Polynomial A ⧸ relations h
    (∃ t : B ⊗[A] B,
      (∀ b : B, ((1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] (1 : B)) * t = 0) ∧
      Algebra.TensorProduct.lmul' A t = 1) ↔
    Ideal.span (Set.range fun i => Ideal.Quotient.mk (relations h) (h i).derivative) = ⊤ := by
  sorry

end OMA.S_mo_275736
