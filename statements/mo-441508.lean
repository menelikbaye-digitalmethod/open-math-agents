import Mathlib

/-! # How dense is the set of rational points of a variety?
https://mathoverflow.net/questions/441508

A Noether-normalization criterion: for a finite dominant projection of an integral affine variety to affine space, it suffices that the projected rational points are Zariski dense in affine space. In coordinate rings a proper closed subvariety is cut out by a nonzero ideal.
-/
namespace OMA.S_mo_441508

abbrev P (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

theorem main : ∀ {K : Type*} [Field K] [Infinite K] {n : ℕ} {A : Type*}
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (π : P K n →ₐ[K] A), Function.Injective π →
    (∀ a : A, ∃ p : Polynomial (P K n), p.Monic ∧ p.eval₂ π.toRingHom a = 0) →
    (∀ f : P K n, f ≠ 0 → ∃ x : A →ₐ[K] K, x (π f) ≠ 0) →
    ∀ I : Ideal A, I ≠ ⊥ → ∃ x : A →ₐ[K] K, ¬ ∀ a ∈ I, x a = 0 := by sorry

end OMA.S_mo_441508
