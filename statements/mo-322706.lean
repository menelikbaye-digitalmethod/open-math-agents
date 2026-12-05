import Mathlib

/-!
# Does a cartesian transformation induce a cartesian transformation on absolute limit cones?

Source: https://mathoverflow.net/questions/322706 (Tashi Walde, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Fix a category or ∞-category `C` with all small limits. We call a natural
transformation `α : f → g` between two functors `f, g : K → C` Cartesian, if for every arrow
`k : a → b` in `K`, the naturality square of `α` over `k` identifies `f(a)` with the fiber
product `g(a) ×_{g(b)} f(b)`, i.e. every naturality square of `α` is a pullback square in `C`.
Denote by `K̄` the cone on `K` (i.e. `K` with an additional initial object `⋆`). For every
diagram `f : K → C` we denote by `f̄ : K̄ → C` the right Kan extension of `f` along the inclusion
`K ↪ K̄`; in other words, `f̄` is a cone that exhibits `f(⋆)` as the limit of the diagram `f`.
The limit cone `f̄ : K̄ → C` is called absolute, if for every functor `F : C → D`, the
composition `F ∘ f̄ : K̄ → D` is still a limit cone. Given a natural transformation `α : f → g`
there is a unique transformation `ᾱ : f̄ → ḡ` which restricts to `α` and is induced by the
universal property of the limit cone.

Question: Let `f̄, ḡ : K̄ → C` be absolute limit cones extending diagrams `f, g : K → C`. If
`α : f → g` is a Cartesian transformation, does it follow that `ᾱ : f̄ → ḡ` is also Cartesian?"

`main` states the positive answer for ordinary categories.

Reading choices, where the source leaves something implicit:
* The source allows "a category or ∞-category"; the statement is the one for ordinary
  categories, with `K` a small category (the source's limits are small limits).
* A limit cone `f̄` is given as a cone `cf` over `f` that is a limit cone; `ᾱ` at the cone point
  `⋆` is the map `cf.pt ⟶ cg.pt` induced by the universal property of `cg`.
* The arrows of `K̄` are those of `K`, the arrows `⋆ → a` for the objects `a` of `K`, and the
  identity of `⋆` (whose naturality square is always a pullback). So `ᾱ` is Cartesian exactly
  when the naturality squares of `α` and the squares over the arrows `⋆ → a` are pullbacks; the
  first part is the hypothesis, so the conclusion is the second part.
* "For every functor `F : C → D`": the target category `D` ranges over the categories of two
  arbitrary universe levels, which are universe parameters of the theorem.

Status (not part of the statement): no answer was posted. A comment gives a counterexample
(the discrete category on two objects) to an earlier version of the question that did not
require the limit cones to be absolute, after which the author restricted the question to
absolute limit cones.

Not stated here: the ∞-categorical version, and the special case `K = Δ` that the author is
mostly concerned about.
-/

namespace OMA.S_mo_322706

open CategoryTheory Limits

universe w v u v' u'

/-- A cone `c` over `f` is an absolute limit cone: its image under every functor
`F : C ⥤ D` is a limit cone. -/
def IsAbsoluteLimit {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K] {f : K ⥤ C}
    (c : Cone f) : Prop :=
  ∀ (D : Type u') [Category.{v'} D] (F : C ⥤ D), Nonempty (IsLimit (F.mapCone c))

/-- A natural transformation is Cartesian: all its naturality squares are pullback squares. -/
def IsCartesian {C : Type u} [Category.{v} C] {K : Type w} [Category.{w} K] {f g : K ⥤ C}
    (α : f ⟶ g) : Prop :=
  ∀ ⦃a b : K⦄ (k : a ⟶ b), IsPullback (f.map k) (α.app a) (α.app b) (g.map k)

theorem main :
    ∀ (C : Type u) [Category.{v} C] [HasLimitsOfSize.{w, w} C]
      (K : Type w) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      IsAbsoluteLimit.{w, v, u, v', u'} cf → IsAbsoluteLimit.{w, v, u, v', u'} cg →
      IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cones.postcompose α).obj cf))
        (α.app a) (cg.π.app a) := by
  sorry

end OMA.S_mo_322706
