import Mathlib

/-!
# A Chern--Simons formula for the Pfaffian in rank four
https://mathoverflow.net/questions/308002

Local exterior calculus: multiplication denotes wedge and D denotes exterior
differentiation. Only the differential algebra laws needed on one-forms are listed.
Skew4 records the six independent upper triangular entries in an oriented frame.
-/
namespace OMA.S_mo_308002

structure Calculus (R : Type*) [Ring R] where
  oneForms : Set R
  D : R →+ R
  dd : ∀ x, D (D x) = 0
  leib : ∀ x ∈ oneForms, ∀ y, D (x*y) = D x*y - x*D y
  alt : ∀ x ∈ oneForms, x*x = 0
  anti : ∀ x ∈ oneForms, ∀ y ∈ oneForms, x*y = -(y*x)
  even : ∀ x ∈ oneForms, ∀ y, y * D x = D x * y

structure Skew4 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

variable {R : Type*} [Ring R]

def connection (C : Calculus R) (A : Skew4 R) : Prop :=
  A.a ∈ C.oneForms ∧ A.b ∈ C.oneForms ∧ A.c ∈ C.oneForms ∧
  A.d ∈ C.oneForms ∧ A.e ∈ C.oneForms ∧ A.f ∈ C.oneForms

/-- Upper triangle of dA + A ∧ A, in lexicographic entry order. -/
def curvature (C : Calculus R) (A : Skew4 R) : Skew4 R :=
  ⟨C.D A.a - (A.b*A.d + A.c*A.e), C.D A.b + (A.a*A.d - A.c*A.f),
   C.D A.c + (A.a*A.e + A.b*A.f), C.D A.d - (A.a*A.b + A.e*A.f),
   C.D A.e + (-(A.a*A.c) + A.d*A.f), C.D A.f - (A.b*A.c + A.d*A.e)⟩

def pf (F : Skew4 R) := F.a*F.f - F.b*F.e + F.c*F.d

/-- A local CS representative, with an asymmetric choice of quadratic primitive. -/
def cs (C : Calculus R) (A : Skew4 R) :=
  A.a*C.D A.f - A.b*C.D A.e + A.c*C.D A.d -
    (A.a*(A.b*A.c) + A.a*(A.d*A.e) + A.b*(A.d*A.f) + A.c*(A.e*A.f))

theorem main : ∀ {R : Type*} [Ring R] (C : Calculus R) (A : Skew4 R),
    connection C A → C.D (cs C A) = pf (curvature C A) := by sorry

end OMA.S_mo_308002
