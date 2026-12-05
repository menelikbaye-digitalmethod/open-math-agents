import Mathlib

/-!
# Can we check smoothness of a morphism after base change to the algebraic closure?

Source: https://mathoverflow.net/questions/442242 (TCiur, 7 March 2023)
Credit: @sobrien032

Question (MathOverflow 442242, TCiur, 2023). The title asks: Can we check smoothness of a
morphism after base change to the algebraic closure? The body adds: "If it helps, I'm looking
at a surjective homomorphism of Abelian varieties `f : A → B` over some field `k`, and I know
that `f_{\overline{k}}` is smooth, but I want to show that `f` is smooth."

`main` states the affirmative answer: for every field `k`, every algebraic closure `K` of `k`
and every morphism of `k`-schemes `f : X ⟶ Y`, the morphism `f` is smooth if and only if its
base change `f_K : X_K ⟶ Y_K` is smooth.

Conventions and readings:
* `k` is an arbitrary field (any characteristic, not assumed perfect) and `K` is any field with
  `IsAlgClosure k K`, i.e. any algebraic closure of `k` (unique up to `k`-isomorphism, so this
  is the same as using one fixed algebraic closure such as `AlgebraicClosure k`).
* A `k`-scheme is a scheme `X` with a structure morphism `p : X ⟶ Spec k`; a morphism of
  `k`-schemes is a morphism of schemes `f : X ⟶ Y` with `f ≫ q = p`.
* `X_K` is the fibre product `X ×_{Spec k} Spec K` (Mathlib's `pullback p g`, where
  `g : Spec K ⟶ Spec k` is induced by `algebraMap k K`), and `f_K` is the induced morphism
  `pullback.map p g q g f (𝟙 _) (𝟙 _)` from `X_K` to `Y_K`.
* Smoothness is Mathlib's `AlgebraicGeometry.Smooth`, the relative notion for a morphism of
  schemes (locally of finite presentation and smooth on affine charts); it is applied to `f` and
  to `f_K`, matching "`f_{\overline{k}}` is smooth" and "`f` is smooth" in the question.
* "Check smoothness after base change" is read in the usual way as: `f` is smooth exactly when
  `f_K` is. The direction the asker needs (smoothness of `f_K` implies smoothness of `f`) is the
  substantive one; the other direction is stability of smoothness under base change.
* The title's question is about arbitrary morphisms, so `main` is stated for arbitrary schemes
  over `k`; the surjective homomorphism of abelian varieties in the body is the asker's
  motivating special case ("If it helps"), which `main` contains.

Not stated: the request for an easy/quick argument or a reference, which is not a mathematical
claim.
-/

namespace OMA.S_mo_442242

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A morphism of `k`-schemes is smooth if and only if its base change to an algebraic closure
of `k` is smooth. -/
theorem main : ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) (h : f ≫ q = p),
    Smooth (pullback.map p (Spec.map (CommRingCat.ofHom (algebraMap k K))) q
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) f (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, h]) (by rw [Category.comp_id, Category.id_comp])) ↔
      Smooth f := by
  sorry

end OMA.S_mo_442242
