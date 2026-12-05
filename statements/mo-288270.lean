import Mathlib

/-!
# Atomic integer parts

Source: https://mathoverflow.net/questions/288270

Let `R` be an ordered ring: a commutative ring with a linear order compatible with addition and
multiplication (so `R` is a domain), with absolute value `|x| = max x (-x)`. A euclidean division
of `(a, b)` with `b ≠ 0` is a pair `(q, r)` with `a = b * q + r` and `0 ≤ r < |b|`. The ring `R`
is discrete if `1` is its least positive element, and it has euclidean divisions if every
`(a, b)` with `b ≠ 0` has one; a discrete ordered ring has euclidean divisions exactly when it is
an integer part of some ordered field. The ring `R` is atomic if every nonzero nonunit of `R` is a
product of irreducible elements. The classical example `ℤ` is atomic, while the known
non-archimedean examples, such as `ℤ + X ℚ[X]` ordered so that `X > ℚ`, are not.

Question: are there atomic discrete ordered rings with euclidean divisions besides `ℤ`? `main`
states the answer yes: some atomic discrete ordered ring with euclidean divisions is not
isomorphic to `ℤ`. A disproof shows that every atomic discrete ordered ring with euclidean
divisions is isomorphic to `ℤ`.

Formalization: an ordered ring is a type with `CommRing`, `LinearOrder` and
`IsStrictOrderedRing` instances, and `|b|` is the lattice absolute value `b ⊔ -b`. Products of
irreducibles are products of finite lists. Isomorphism with `ℤ` is taken as rings; this is the
same as isomorphism of ordered rings, since the usual order is the only one making `ℤ` an ordered
ring. The rings range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_288270

def IsDiscreteOrdered (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∀ x : R, 0 < x → 1 ≤ x

def HasEuclideanDivisions (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ 0 ≤ r ∧ r < |b|

def IsAtomicRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : R, x ≠ 0 → ¬IsUnit x → ∃ l : List R, (∀ y ∈ l, Irreducible y) ∧ l.prod = x

theorem main : ∃ (R : Type) (_ : CommRing R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R),
    IsDiscreteOrdered R ∧ HasEuclideanDivisions R ∧ IsAtomicRing R ∧ ¬Nonempty (R ≃+* ℤ) := by
  sorry

end OMA.S_mo_288270
