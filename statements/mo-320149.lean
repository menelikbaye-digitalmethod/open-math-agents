import Mathlib

/-!
# Connecting two complex points by a connected affine curve

Source: https://mathoverflow.net/questions/320149 (Mendieta, 2019-01-05; CC BY-SA).
Credit: @Toolbloxindex

The two given maps to the complex numbers have a common domain, a finitely generated commutative
unital associative complex algebra with exactly two idempotents. Does it exist a map ${c : A \rightarrow C}$ (always in ${\cal A}$) with $C$ a curve such that both $f$ and $g$ factor through $c$? (I.e. such that there are maps ${f', g' : C \rightarrow \mathbb{C}}$ such that ${f' c = f}$ and ${g' c = g}$.)

Conventions: The base field is Mathlib's `ℂ`. Both algebra carriers lie in the same arbitrary
universe. The algebras use `CommRing` and `Algebra ℂ`, finite generation is `Algebra.FiniteType`,
and the maps are `AlgHom`s over `ℂ`. Connectedness means that the idempotents are precisely the
distinct elements zero and one, using `IsIdempotentElem`. A curve is such a finitely generated
connected algebra with `ringKrullDim` equal to one in `WithBot ℕ∞`. This allows reducible and
nonreduced curves. The two maps may coincide. Factorization uses equality of composed algebra
homomorphisms.

Not stated here: the comments' irreducible-variety result and the related notion of rational connectedness.
-/

namespace OMA.S_mo_320149

universe u

/-- A commutative ring has exactly two idempotents if zero and one are distinct and exhaust them. -/
def HasExactlyTwoIdempotents (R : Type u) [CommRing R] : Prop :=
  (0 : R) ≠ 1 ∧ ∀ e : R, (IsIdempotentElem e → (e = 0 ∨ e = 1))

theorem main :
    ∀ (A : Type u) [CommRing A] [Algebra ℂ A],
      (Algebra.FiniteType ℂ A → HasExactlyTwoIdempotents A →
        ∀ (f g : A →ₐ[ℂ] ℂ),
          ∃ (C : Type u) (_ : CommRing C) (_ : Algebra ℂ C),
            Algebra.FiniteType ℂ C ∧ HasExactlyTwoIdempotents C ∧ ringKrullDim C = 1 ∧
              ∃ (c : A →ₐ[ℂ] C) (f' g' : C →ₐ[ℂ] ℂ),
                f'.comp c = f ∧ g'.comp c = g) := by
  sorry

end OMA.S_mo_320149
