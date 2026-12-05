import Mathlib
/-! # Geometric obstruction for local existence of Killing fields
https://mathoverflow.net/questions/331164

An algebraic formalization of the curvature computation for the prolongation
connection. The displayed identity is the obstruction component; the vector
component vanishes by the first Bianchi identity.
-/
namespace OMA.S_mo_331164
variable {V : Type*} [AddCommGroup V]
abbrev EndV (V : Type*) [AddCommGroup V] := V →+ V
def comm (A B : EndV V) := A.comp B - B.comp A
def R (D : V →+ EndV V) (br : V → V → V) (x y : V) := comm (D x) (D y) - D (br x y)
def dR (D : V →+ EndV V) (br : V → V → V) (x y z : V) := comm (D x) (R D br y z) - R D br (D x y) z - R D br y (D x z)
def barD (D : V →+ EndV V) (br : V → V → V) (x : V) (s : V × EndV V) : V × EndV V := (D x s.1 - s.2 x, comm (D x) s.2 - R D br x s.1)
theorem main : ∀ (D : V →+ EndV V) (br : V → V → V),
 (∀ x y, br x y = D x y - D y x) →
 (∀ x y z, R D br x y z + R D br y z x + R D br z x y = 0) →
 (∀ x y z, dR D br x y z - dR D br y x z + dR D br z x y = 0) →
 ∀ x y z (F : EndV V),
 barD D br x (barD D br y (z,F)) - barD D br y (barD D br x (z,F)) - barD D br (br x y) (z,F) =
 (0, dR D br z x y + comm (R D br x y) F + R D br x (F y) - R D br y (F x)) := by sorry
end OMA.S_mo_331164
