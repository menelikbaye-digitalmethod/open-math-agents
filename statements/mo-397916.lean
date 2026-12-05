import Mathlib

/-!
# Torsors are geometric quotients

Source: https://mathoverflow.net/questions/397916 (Samantha Smith, 20 July 2021)
Credit: @sobrien032

Question. “I can prove the first three conditions of Mumford's definition, but I don't know
how to prove that $O_{X}=f_{\ast}\mathcal{O}_{P}^{G}$. Can you help me or at least provide me
with some references?”

`main` states that the canonical pullback to the sheaf of invariant sections is an isomorphism.

* `X` and `P` are schemes. Faithfully flat means flat and surjective, and finite type
  means locally of finite type and quasi-compact as a morphism.
* `G` is a group scheme over `X`, viewed as a group object in `Over X`. A group scheme
  originally over a common base is used after base change to `X`. The action on `P`
  is an action in the same slice, so it preserves `f`. We use a left action, with
  projection `p : G ×ₓ P ⟶ P` and action `a : G ×ₓ P ⟶ P`. A right action is
  converted by swapping factors and inverting the group element. The torsor condition
  is that the comparison with components `p` and `a` to `P ×ₓ P` is an isomorphism.
* The pushforward of the invariant sections means the equalizer of the two pullbacks
  along `p` and `a`. Over every open `U` of `X`, it consists of the sections on
  `f⁻¹(U)` whose two pullbacks agree on `(p ≫ f)⁻¹(U)`. The equalizer in presheaves
  of commutative rings computes this sheaf with its restriction maps. The comparison
  from `𝒪_X` is the factorization into this equalizer of the pullback along `f`.
* The first three quotient conditions are background the asker already handles. The
  request for help or references does not add a mathematical assertion.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped MonoidalCategory

namespace OMA.S_mo_397916

/-- Pull sections on `P` back along a map `a : D ⟶ P` over `X`, with
the direct images of both structure sheaves taken on `X`. -/
def pullbackOver {X P D : Scheme} (f : P ⟶ X) (q : D ⟶ X)
    (a : D ⟶ P) (h : q = a ≫ f) :
    f.base _* P.presheaf ⟶ q.base _* D.presheaf where
  app U := a.appLE (f ⁻¹ᵁ U.unop) (q ⁻¹ᵁ U.unop) (by rw [h]; rfl)
  naturality := by
    intro U V i
    change P.presheaf.map _ ≫ a.appLE _ _ _ = a.appLE _ _ _ ≫ D.presheaf.map _
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Invariant sections are the equalizer of pullback along the projection and the action. -/
noncomputable def invariantSections {X P D : Scheme} (f : P ⟶ X)
    (p a : D ⟶ P) (h : p ≫ f = a ≫ f) : X.carrier.Presheaf CommRingCat :=
  equalizer (pullbackOver f (p ≫ f) p rfl) (pullbackOver f (p ≫ f) a h)

/-- The canonical pullback from the base structure sheaf to the invariant sections. -/
noncomputable def invariantPullback {X P D : Scheme} (f : P ⟶ X)
    (p a : D ⟶ P) (h : p ≫ f = a ≫ f) :
    X.presheaf ⟶ invariantSections f p a h :=
  equalizer.lift f.c (by
    apply NatTrans.ext
    funext U
    change f.app U.unop ≫ p.appLE _ _ _ = f.app U.unop ≫ a.appLE _ _ _
    have samePullback (b c : D ⟶ X) (e : c = b) :
        b.appLE U.unop (c ⁻¹ᵁ U.unop) (by rw [e]) =
          c.appLE U.unop (c ⁻¹ᵁ U.unop) le_rfl := by
      subst b
      rfl
    exact (Scheme.Hom.comp_appLE p f U.unop _ _).symm.trans
      ((samePullback _ _ h).symm.trans (Scheme.Hom.comp_appLE a f U.unop _ _)))

/-- For a faithfully flat torsor of finite type, the base sheaf equals the invariant direct image. -/
theorem main : ∀ (X P : Scheme) (f : P ⟶ X) [Flat f] [Surjective f]
    [LocallyOfFiniteType f] [QuasiCompact f] (G : Over X),
    letI : CartesianMonoidalCategory (Over X) := Over.cartesianMonoidalCategory X
    ∀ [GrpObj G] [ModObj G (Over.mk f)],
      let p := (CartesianMonoidalCategory.snd G (Over.mk f)).left
      let a := (ModObj.smul (M := G) (X := Over.mk f)).left
      let h : p ≫ f = a ≫ f :=
        (CartesianMonoidalCategory.snd G (Over.mk f)).w.trans
          (ModObj.smul (M := G) (X := Over.mk f)).w.symm
      IsIso (pullback.lift p a h) → IsIso (invariantPullback f p a h) := by
  sorry

end OMA.S_mo_397916
