import Mathlib

/-! # Hilbert scheme of points concentrated in a given point
Source: https://mathoverflow.net/questions/359178

We use the basis chart `(1,x,y)` of the length-three Hilbert scheme of the
complex affine plane. Its coordinates are commuting multiplication matrices
whose first columns represent `x,y`. The punctual fiber at the origin is cut
out by the vanishing of the power sums of degrees 1, 2, 3 for all linear
combinations of the two matrices (equivalently, their characteristic
polynomials are `T³`, by Newton identities). This is the zero fiber of the
Hilbert–Chow map: in characteristic zero the polarized power sums of total
degree at most three generate the multisymmetric functions of three points.
The theorem exhibits a failure of the infinitesimal lifting criterion in
this open chart of the punctual fiber.
-/
namespace OMA.S_mo_359178
open Polynomial
noncomputable section
abbrev J (n : ℕ) := ℂ[X] ⧸ Ideal.span ({(X : ℂ[X]) ^ n} : Set ℂ[X])
def q (n : ℕ) : ℂ[X] →+* J n := Ideal.Quotient.mk _
def red : J 3 →+* J 2 := Ideal.Quotient.factor (Ideal.span_le.mpr (by
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  apply Ideal.mem_span_singleton.mpr
  exact ⟨X, by ring⟩))
abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
def punctual {R : Type} [CommRing R] (A B : Mat R) : Prop :=
  (∀ i, A i 0 = if i = 1 then 1 else 0) ∧
  (∀ i, B i 0 = if i = 2 then 1 else 0) ∧
  A * B = B * A ∧
  ∀ (u v : R) (k : Fin 3), Matrix.trace ((u • A + v • B) ^ (k.val + 1)) = 0

theorem main : ∃ A B : Mat (J 2), punctual A B ∧
    ¬ ∃ C D : Mat (J 3), punctual C D ∧ C.map red = A ∧ D.map red = B := by sorry
end
end OMA.S_mo_359178
