import Mathlib
/-! # How to interpret compositional diagrams for quantum sets algebraically
https://mathoverflow.net/questions/410771

Work on the C*-algebra side of the SSFA correspondence, with the tracial
Hilbert inner product (right multiplication by x has adjoint right
multiplication by x*). In product orthonormal coordinates the coefficient of
μ†(1) on (i,j) is ⟪μ(eᵢ ⊗ eⱼ),1⟫. -/
namespace OMA.S_mo_410771
open Matrix
open scoped InnerProductSpace
noncomputable def cup {I A : Type*} [Fintype I] [NormedAddCommGroup A] [InnerProductSpace ℂ A] [Mul A] [One A] (e : OrthonormalBasis I ℂ A) : Matrix I I ℂ := fun i j => inner ℂ (e i * e j) (1 : A)
noncomputable def coords {I A : Type*} [Fintype I] [NormedAddCommGroup A] [InnerProductSpace ℂ A] (e : OrthonormalBasis I ℂ A) (a : I → ℂ) : A := ∑ i, a i • e i
theorem main : ∀ {I J A B : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [NormedRing A] [InnerProductSpace ℂ A] [StarRing A] [StarModule ℂ A] [Nontrivial A]
    [NormedRing B] [InnerProductSpace ℂ B] [StarRing B] [StarModule ℂ B] [Nontrivial B]
    (e : OrthonormalBasis I ℂ A) (g : OrthonormalBasis J ℂ B)
    (hA : ∀ x y z : A, inner ℂ (x*y) z = inner ℂ x (z * star y))
    (hB : ∀ x y z : B, inner ℂ (x*y) z = inner ℂ x (z * star y)) (f : Matrix J I ℂ),
    (∀ a i, ((cup e).mulVec (star a)) i = inner ℂ (e i) (star (coords e a))) ∧
    ((∀ a, coords g (f.mulVec ((cup e).mulVec (star a))) = star (coords g (f.mulVec a))) ↔
      f * cup e = cup g * f.conjTranspose.transpose) ∧
    ((∀ b, coords e (f.conjTranspose.mulVec ((cup g).mulVec (star b))) = star (coords e (f.conjTranspose.mulVec b))) ↔
      f.conjTranspose * cup g = cup e * f.transpose) := by sorry
end OMA.S_mo_410771
