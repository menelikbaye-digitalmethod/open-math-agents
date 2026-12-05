import Mathlib

/-! # Concretely checking the descent condition for an elliptic-curve isomorphism
Source: https://mathoverflow.net/questions/255679

We test equality of the two pulled-back maps on the affine chart, by the functor of points. Inequality already on this chart obstructs descent of the projective isomorphism.
-/
namespace OMA.S_mo_255679

abbrev K := QuadraticAlgebra ℚ 2 0
abbrev T := TensorProduct ℚ K K
def root : K := QuadraticAlgebra.omega
def incl₁ : K →ₐ[ℚ] T := Algebra.TensorProduct.includeLeft
def incl₂ : K →ₐ[ℚ] T := Algebra.TensorProduct.includeRight
abbrev Chart (R : Type*) [CommRing R] (a : R) := {p : R × R // p.1 ^ 3 - p.1 = a * p.2 ^ 2}

/-- Coordinates of the given isomorphism on the affine chart after scalar extension. -/
def pull (R : Type*) [CommRing R] (f : K →+* R) (p : Chart R 2) : Chart R 1 :=
  ⟨(p.1.1, f root * p.1.2), by
    have hw : root ^ 2 = 2 := by
      rw [pow_two]
      apply QuadraticAlgebra.ext
      · change (0 * 0 + 2 * 1 * 1 : ℚ) = 2
        norm_num
      · change (0 * 1 + 1 * 0 + 0 * 1 * 1 : ℚ) = 0
        norm_num
    have h : f root ^ 2 = 2 := by rw [← map_pow, hw, map_ofNat]
    simpa only [mul_pow, h, one_mul] using (show p.1.1 ^ 3 - p.1.1 = 2 * p.1.2^2 from p.2)⟩

/-- The two projections give different chart maps over the overlap: they do not agree on all its algebra-valued points. -/
theorem main : ¬ (∀ (R : Type) [CommRing R] (g : T →+* R) (p : Chart R 2),
    pull R (g.comp incl₁.toRingHom) p = pull R (g.comp incl₂.toRingHom) p) := by sorry
end OMA.S_mo_255679
