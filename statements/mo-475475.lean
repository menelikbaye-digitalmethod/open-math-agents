import Mathlib

/-! # Some details about relationship between central charges and second cohomology group of the Lie algebra
https://mathoverflow.net/questions/475475 -/
namespace OMA.S_mo_475475
variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

structure Cocycles where
  form : L →ₗ[ℝ] L →ₗ[ℝ] ℝ
  alternating : ∀ x, form x x = 0
  jacobi : ∀ x y z, form x ⁅y,z⁆ + form y ⁅z,x⁆ + form z ⁅x,y⁆ = 0

/-- Second cohomology with trivial real coefficients, presented by its quotient relation. -/
def cohomologySetoid : Setoid (Cocycles L) where
  r c d := ∃ f : L →ₗ[ℝ] ℝ, ∀ x y, d.form x y = c.form x y - f ⁅x,y⁆
  iseqv := by
    constructor
    · intro c; exact ⟨0, by simp⟩
    · rintro c d ⟨f,h⟩; exact ⟨-f, fun x y => by simp [h] <;> ring⟩
    · rintro c d e ⟨f,h⟩ ⟨g,k⟩; exact ⟨f+g, fun x y => by simp [h,k] <;> ring⟩

def zeroCocycle : Cocycles L := ⟨0, by simp, by simp⟩

def bracket (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (u v : ℝ × L) : ℝ × L := (B u.2 v.2, ⁅u.2,v.2⁆)
def shift (f : L →ₗ[ℝ] ℝ) (u : ℝ × L) : ℝ × L := (u.1 + f u.2,u.2)

/-- The scalar Jacobi condition is the cocycle identity. Changes of lifts preserve precisely the cohomology class, and all charges are removable exactly when H² is zero. -/
theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L],
    (∀ B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ,
      (∀ u v w, bracket L B u (bracket L B v w) + bracket L B v (bracket L B w u) + bracket L B w (bracket L B u v) = 0) ↔
      ∀ x y z, B x ⁅y,z⁆ + B y ⁅z,x⁆ + B z ⁅x,y⁆ = 0) ∧
    (∀ c d : Cocycles L,
      Quotient.mk (cohomologySetoid L) c = Quotient.mk (cohomologySetoid L) d ↔
      ∃ f : L →ₗ[ℝ] ℝ, ∀ u v, shift L f (bracket L d.form u v) = bracket L c.form (shift L f u) (shift L f v)) ∧
    (Subsingleton (Quotient (cohomologySetoid L)) ↔
      ∀ c : Cocycles L, ∃ f : L →ₗ[ℝ] ℝ, ∀ u v, shift L f (bracket L (zeroCocycle L).form u v) = bracket L c.form (shift L f u) (shift L f v)) := by sorry
end OMA.S_mo_475475
