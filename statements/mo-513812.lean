import Mathlib

/-!
# Are amenable subalgebras of amenable Banach algebras inverse closed?

Source: https://mathoverflow.net/questions/513812 (Onur Oktay, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `A` be an amenable unital Banach algebra, `B` an amenable closed subalgebra
such that `1 ∈ B`. Must `B` be inverse-closed in `A`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach algebras are over the complex numbers.
* Amenable is meant in the sense of B. E. Johnson: every bounded derivation from the algebra
  into the dual of a Banach bimodule is inner. A Banach `A`-bimodule `X` is given below by
  its two actions, as bounded bilinear maps `l a x = a · x` and `r a x = x · a` satisfying
  the bimodule identities. The dual `X*` carries the actions `(a · φ)(x) = φ(x · a)` and
  `(φ · a)(x) = φ(a · x)`; a derivation is a bounded linear map `D : A → X*` with
  `D(ab) = a · D(b) + D(a) · b`, and it is inner when `D(a) = a · φ - φ · a` for some
  `φ ∈ X*`. Bimodules range over the universe of `A`.
* `B` is inverse-closed in `A` when every element of `B` that is invertible in `A` has its
  inverse in `B`.

Status (not part of the statement): no answer was posted under the source.
-/

namespace OMA.S_mo_513812

universe u

/-- Amenability of a Banach algebra in the sense of Johnson: every bounded derivation into a
dual Banach bimodule is inner. The bimodule `X` is given by its left action `l` and its right
action `r` (`l a x = a · x`, `r a x = x · a`). -/
def IsAmenable (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (l r : A →L[ℂ] X →L[ℂ] X),
    (∀ a b : A, l (a * b) = (l a).comp (l b)) →
    (∀ a b : A, r (a * b) = (r b).comp (r a)) →
    (∀ a b : A, (l a).comp (r b) = (r b).comp (l a)) →
    ∀ D : A →L[ℂ] X →L[ℂ] ℂ,
      (∀ (a b : A) (x : X), D (a * b) x = D b (r a x) + D a (l b x)) →
      ∃ φ : X →L[ℂ] ℂ, ∀ (a : A) (x : X), D a x = φ (r a x) - φ (l a x)

theorem main :
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (B : Subalgebra ℂ A),
      IsClosed (B : Set A) → IsAmenable A → IsAmenable B →
      ∀ b ∈ B, ∀ a : A, a * b = 1 → b * a = 1 → a ∈ B := by
  sorry

end OMA.S_mo_513812
