import Mathlib

/-! # Tangent complex of dgla/ twisted dgla
https://mathoverflow.net/questions/232651

We test the proposed implication on strict morphisms of rational DGLAs supported in degrees 0 and 1. Strict morphisms have no higher Taylor terms, so all twist series are finite. A counterexample here disproves the general implication.
-/
namespace OMA.S_mo_232651

/-- `b` is the degree zero bracket, `r x u = [x,u]` the action on degree one. The reverse bracket is its negative and the (1,1) bracket vanishes by degree. These are precisely the nonautomatic Jacobi and differential identities. -/
structure Two (A B : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] where
  d : A →ₗ[ℚ] B
  b : A →ₗ[ℚ] A →ₗ[ℚ] A
  r : A →ₗ[ℚ] B →ₗ[ℚ] B
  alt : ∀ x, b x x = 0
  jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)
  rep : ∀ x y u, r x (r y u) = r (b x y) u + r y (r x u)
  der : ∀ x y, d (b x y) = r x (d y) - r y (d x)

variable {A B C D : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

structure Strict (G : Two A B) (H : Two C D) where
  f : A →ₗ[ℚ] C
  g : B →ₗ[ℚ] D
  chain : ∀ x, g (G.d x) = H.d (f x)
  br : ∀ x y, f (G.b x y) = H.b (f x) (f y)
  act : ∀ x u, g (G.r x u) = H.r (f x) (g u)

/-- Bijectivity on H⁰ = kernel and H¹ = cokernel, expressed on representatives (using linearity for injectivity). -/
def QI (d : A →ₗ[ℚ] B) (e : C →ₗ[ℚ] D) (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] D) : Prop :=
  (∀ x, d x = 0 → f x = 0 → x = 0) ∧
  (∀ z, e z = 0 → ∃ x, d x = 0 ∧ f x = z) ∧
  (∀ u, (∃ z, e z = g u) → ∃ x, d x = u) ∧
  (∀ v, ∃ u z, v = g u + e z)

/-- Every degree-one element is MC because degree two vanishes. -/
def tw (G : Two A B) (w : B) := G.d - G.r.flip w

/-- Necessary strict two-term case of the proposed twisting theorem. The image MC element is `F.g w` and the twisted linear term is unchanged. -/
theorem main : ∀ (A B C D : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D] (G : Two A B) (H : Two C D) (F : Strict G H) (w : B), QI G.d H.d F.f F.g → QI (tw G w) (tw H (F.g w)) F.f F.g := by sorry
end OMA.S_mo_232651
