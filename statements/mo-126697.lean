import Mathlib

/-! # Trivial deformation of a smooth affine scheme over a complete DVR

Source: https://mathoverflow.net/questions/126697

In the mixed-characteristic example A = ℤ_p, the proposed trivial deformation
by fiber product would require a morphism Spec(ℤ/p²) → Spec(ℤ/p), hence a
unital ring homomorphism in the opposite direction. No such base morphism
exists, for any prime p. Thus this answers the question about fiber-product
trivial deformation negatively; it does not assert that smooth lifts fail to
exist. The obstruction is on the bases, independently of the smooth affine
finite-type scheme X.
-/
namespace OMA.S_mo_126697

theorem main : ∀ p : ℕ, p.Prime → ¬ Nonempty (ZMod p →+* ZMod (p ^ 2)) := by
  sorry

end OMA.S_mo_126697
