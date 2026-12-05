import Mathlib

/-!
# Limits over fibered categories (a Fubini theorem for fibrations)

Source: https://mathoverflow.net/questions/497244

The question: let `π : J ⟶ I` be a fibration of categories and `F : J ⥤ C` a diagram.
Is there an isomorphism `lim_J F ≅ lim_{i : I} (lim_{J_i} F_i)`, where `J_i` is the fiber
of `π` above `i` and `F_i` is the restriction of `F` to `J_i`? This is the main (and only)
yes/no claim of the question, and `main` states it affirmatively.

Conventions and reading choices.
* `fibration` is a Grothendieck fibration: `p.IsFibered` of Mathlib (every morphism of the base
  has a Cartesian lift with prescribed codomain, and Cartesian morphisms compose).
* The fiber `J_i` is Mathlib's `p.Fiber i` (objects `a` with `p.obj a = i`, morphisms lying
  over `𝟙 i`), and `F_i` is `Functor.Fiber.fiberInclusion ⋙ F`. An object `j` of `J` is seen
  in its own fiber `p.Fiber (p.obj j)` as `Functor.Fiber.mk rfl`.
* `lim` is the ordinary categorical limit. The limits which the displayed formula mentions are
  assumed to exist where the question takes them for granted: `HasLimit F` and `HasLimit F_i`
  for every `i`. Nothing else is assumed on `C`, and the three categories live in arbitrary
  universes (the question's smallness of `J` is only there to make limits exist).
* The right-hand side needs `i ↦ lim_{J_i} F_i` to be a functor on `I`; the question leaves this
  functor implicit. It is stated here through its universal property: a functor `G : I ⥤ C`
  with, for every `i`, a cone `t i` from `G.obj i` to `F_i` which is a limit cone, such that
  for every `f : i ⟶ i'` of `I` and every morphism `φ : a ⟶ b` of `J` lying over `f`
  (`a` above `i`, `b` above `i'`) one has `t_i(a) ≫ F φ = G f ≫ t_{i'}(b)`. Since every `b`
  above `i'` admits a (Cartesian) lift of `f`, these equations determine `G` on morphisms, so
  `G` is the functor of fiberwise limits, unique up to unique isomorphism.
* The conclusion: such a `G` exists, it has a limit, and there is an isomorphism
  `e : limit F ≅ limit G` compatible with the projections, i.e. for every object `j` of `J`
  the composite `limit F ⟶ limit G ⟶ G (p j) ⟶ F j` is the projection `limit.π F j`.
-/

namespace OMA.S_mo_497244

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

theorem main : ∀ {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {C : Type u₃} [Category.{v₃} C] (p : J ⥤ I) [p.IsFibered] (F : J ⥤ C) [HasLimit F]
    [∀ i : I, HasLimit (Functor.Fiber.fiberInclusion (p := p) (S := i) ⋙ F)],
    ∃ (G : I ⥤ C)
      (t : ∀ i : I, (Functor.const (p.Fiber i)).obj (G.obj i) ⟶
        Functor.Fiber.fiberInclusion ⋙ F),
      (∀ i : I, Nonempty (IsLimit (Cone.mk (G.obj i) (t i)))) ∧
      (∀ (i i' : I) (f : i ⟶ i') (a : p.Fiber i) (b : p.Fiber i')
        (φ : Functor.Fiber.fiberInclusion.obj a ⟶ Functor.Fiber.fiberInclusion.obj b),
        p.IsHomLift f φ → (t i).app a ≫ F.map φ = G.map f ≫ (t i').app b) ∧
      ∃ (_ : HasLimit G) (e : limit F ≅ limit G), ∀ j : J,
        e.hom ≫ limit.π G (p.obj j) ≫ (t (p.obj j)).app (Functor.Fiber.mk rfl) =
          limit.π F j := by
  sorry

end OMA.S_mo_497244
