import Mathlib
/-! # Is the associated algebra of a quadratic filtered algebra again quadratic?
https://mathoverflow.net/questions/433596

Commutative case. A surjective generator map induces the exhaustive word-length
filtration. In its associated graded presentation the homogeneous relations of
positive degree n are exactly the forms whose image has a representative of
degree strictly less than n.
-/
namespace OMA.S_mo_433596
open MvPolynomial
abbrev P (k V : Type) [Field k] := MvPolynomial V k
def quadratic (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∃ (V : Type) (f : P k V →ₐ[k] A), Function.Surjective f ∧
    RingHom.ker f.toRingHom = Ideal.span {p | f p = 0 ∧ p.totalDegree ≤ 2}
def rel {k A V : Type} [Field k] [CommRing A] [Algebra k A]
    (f : P k V →ₐ[k] A) (n : ℕ) (p : P k V) : Prop :=
  p.IsHomogeneous n ∧ ∃ q : P k V, (q = 0 ∨ q.totalDegree < n) ∧ f p = f q
theorem main : ∀ (k A V : Type) [Field k] [CommRing A] [Algebra k A],
  quadratic k A → ∀ (f : P k V →ₐ[k] A), Function.Surjective f →
    (∀ p, rel f 1 p → p = 0) →
    ∀ n p, rel f n p → p ∈ Ideal.span {q | rel f 2 q} := by sorry
end OMA.S_mo_433596
