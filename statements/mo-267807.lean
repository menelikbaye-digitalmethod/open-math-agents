import Mathlib
/-! # G is p-divisible, about the affine rings of G[p]
https://mathoverflow.net/questions/267807

We work with the represented functor of points of any level of the group. `Law` is its natural abelian group law, not a Hopf structure on its ring. Finite local freeness is not needed for the following description, so it applies to all the levels simultaneously.
-/
namespace OMA.S_mo_267807
universe u
structure Law (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] where
  grp (T : Type u) [CommRing T] [Algebra R T] : AddCommGroup (B →ₐ[R] T)
  natural {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U] (k : T →ₐ[R] U) (x y : B →ₐ[R] T) :
    letI := grp T; letI := grp U; k.comp (x+y) = k.comp x + k.comp y
/-- Scalar-valued functions natural in the test algebra. -/
structure FunctionOn (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] where
  val {T : Type u} [CommRing T] [Algebra R T] : (B →ₐ[R] T) → T
  natural {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U] (k : T →ₐ[R] U) (x : B →ₐ[R] T) : val (k.comp x) = k (val x)
def pair {R B T : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommRing T] [Algebra R T] (x y : B →ₐ[R] T) : TensorProduct R B B →ₐ[R] T := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all ..)
/-- Elements are precisely natural scalar-valued functions. The group law reconstructs comultiplication, counit and antipode with their convolution formulas. The final conclusion gives the equations defining the p^n-torsion closed subgroup inside any affine level: its coordinate ring is the quotient by this ideal. -/
theorem main : ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] (L : Law R B),
  (∀ f : FunctionOn R B, ∃! b : B, ∀ (T : Type u) [CommRing T] [Algebra R T] (x : B →ₐ[R] T), f.val x = x b) ∧
  (∃ (d : B →ₐ[R] TensorProduct R B B) (e : B →ₐ[R] R) (s : B →ₐ[R] B), ∀ (T : Type u) [CommRing T] [Algebra R T] (x y : B →ₐ[R] T), letI := L.grp T; (pair x y).comp d = x + y ∧ (Algebra.ofId R T).comp e = 0 ∧ x.comp s = -x) ∧
  (∀ (p n : ℕ), ∃ I : Ideal B, ∀ (T : Type u) [CommRing T] [Algebra R T] (x : B →ₐ[R] T), letI := L.grp T; I ≤ RingHom.ker x.toRingHom ↔ (p^n) • x = 0) := by sorry
end OMA.S_mo_267807
