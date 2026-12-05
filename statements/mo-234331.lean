import Mathlib
/-! # Poincaré–Birkhoff–Witt theorem for Leibniz algebras
Source: https://mathoverflow.net/questions/234331
-/
namespace OMA.S_mo_234331
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
abbrev F (R L : Type*) [CommRing R] := FreeAlgebra R (L ⊕ L)
def l (R : Type*) [CommRing R] (x : L) : F R L := FreeAlgebra.ι R (.inl x)
def r (R : Type*) [CommRing R] (x : L) : F R L := FreeAlgebra.ι R (.inr x)
/-- Defining relations of the two-sided Loday–Pirashvili envelope (left convention). -/
inductive Rel (B : L →ₗ[R] L →ₗ[R] L) : F R L → F R L → Prop
  | la (x y : L) : Rel B (l R (x+y)) (l R x + l R y)
  | ra (x y : L) : Rel B (r R (x+y)) (r R x + r R y)
  | ls (a : R) (x : L) : Rel B (l R (a • x)) (a • l R x)
  | rs (a : R) (x : L) : Rel B (r R (a • x)) (a • r R x)
  | ll (x y : L) : Rel B (l R (B x y)) (l R x * l R y - l R y * l R x)
  | lr (x y : L) : Rel B (r R (B x y)) (l R x * r R y - r R y * l R x)
  | rr (x y : L) : Rel B (r R y * (r R x + l R x)) 0
abbrev U (B : L →ₗ[R] L →ₗ[R] L) := RingQuot (Rel B)
def leftGen (B : L →ₗ[R] L →ₗ[R] L) (x : L) : U B := RingQuot.mkAlgHom R (Rel B) (l R x)
def rightGen (B : L →ₗ[R] L →ₗ[R] L) (x : L) : U B := RingQuot.mkAlgHom R (Rel B) (r R x)
/-- The right generators form a split linear copy; its bracket is recovered
using both kinds of generators. A nonzero square obstructs an embedding
with the ordinary commutator bracket. This applies in particular to free algebras. -/
theorem main : ∀ (R : Type u) [CommRing R] (L : Type v) [AddCommGroup L] [Module R L]
    (B : L →ₗ[R] L →ₗ[R] L),
    (∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) →
    (∃ i : L →ₗ[R] U B, ∃ p : U B →ₗ[R] L,
      (∀ x, i x = rightGen B x) ∧ Function.LeftInverse p i ∧
      (∀ x y, i (B x y) = leftGen B x * i y - i y * leftGen B x)) ∧
    ((∃ x, B x x ≠ 0) → ¬ ∃ j : L →ₗ[R] U B, Function.Injective j ∧
        ∀ x y, j (B x y) = j x * j y - j y * j x) := by sorry
end OMA.S_mo_234331
