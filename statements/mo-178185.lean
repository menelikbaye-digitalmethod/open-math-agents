import Mathlib

/-!
# Extending a finite morphism over a quasi-compact dense open to the whole scheme

Source: https://mathoverflow.net/questions/178185

The question: let `U` be a quasi-compact open dense subscheme of a scheme `S` and let
`X ⟶ U` be a finite surjective morphism. Does there exist a finite morphism `Y ⟶ S` such
that the `U`-scheme `Y_U` is isomorphic to `X`?

`main` is the affirmative claim, exactly as displayed, for an arbitrary scheme `S`.

Conventions and reading choices.
* Schemes are Mathlib schemes in universe 0 (`Scheme.{0}`).
* An open subscheme `U` of `S` is an open subset `U : S.Opens` with its induced scheme
  structure (the coercion of `U` to a scheme, with inclusion `U.ι`).
* Quasi-compact: the subset `U` of the underlying space of `S` is compact (`IsCompact`,
  no Hausdorff condition). Dense: `U` is topologically dense in `S`.
* Finite and surjective are Mathlib's `AlgebraicGeometry.IsFinite` and
  `AlgebraicGeometry.Surjective`.
* `Y_U` is the fibre product `pullback g U.ι` with its second projection to `U`; it is
  isomorphic to `X` as a `U`-scheme when the two are isomorphic in the category `Over U`.
* The asker adds: if that helps, feel free to assume that all schemes are Noetherian or
  that all maps are of finite presentation. These optional assumptions are NOT part of
  `main`: `main` is the question as first displayed, for every scheme `S`. A reader should
  know that under such assumptions (already for `S` quasi-compact and quasi-separated) the
  answer is yes by a standard argument via Zariski's Main Theorem (not formalized here),
  so the truth value of `main` is decided by schemes `S` that are not quasi-separated.
-/

namespace OMA.S_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ (S : Scheme.{0}) (U : S.Opens), IsCompact (U : Set S) → Dense (U : Set S) →
    ∀ (X : Scheme.{0}) (f : X ⟶ (U : Scheme.{0})), IsFinite f → Surjective f →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ S), IsFinite g ∧
      Nonempty (Over.mk (pullback.snd g U.ι) ≅ Over.mk f) := by
  sorry

end OMA.S_mo_178185
