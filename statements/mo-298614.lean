import Mathlib

/-!
# MathOverflow 298614

Source: https://mathoverflow.net/questions/298614

If `G` is a smooth connected commutative algebraic group over an algebraically
closed field, is the ring `End(G)` of algebraic-group endomorphisms always
left Noetherian, and always right Noetherian? This is known when `G` is an
abelian variety, and when `G` is a connected commutative linear algebraic
group over `ℂ`. There are no answers or comments on the post, and no
settling reference was found.
-/

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory

namespace OMA.S_mo_298614

noncomputable section

universe u

instance {K : Type u} [Field K] :
    CartesianMonoidalCategory (Over (Spec (.of K))) :=
  Over.cartesianMonoidalCategory _

instance {K : Type u} [Field K] :
    BraidedCategory (Over (Spec (.of K))) :=
  Over.braidedCategory _

/-- The abelian group of group-scheme endomorphisms of a commutative group
object, written additively. -/
abbrev EndAdd {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) : Type _ :=
  Additive (G.toGrp ⟶ G.toGrp)

instance {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) :
    CommGroup (G.toGrp ⟶ G.toGrp) :=
  inferInstanceAs
    (CommGroup ((yonedaCommGrpGrpObj G).obj (Opposite.op G.toGrp)))

instance {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) :
    AddCommGroup (EndAdd G) :=
  inferInstance

instance {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) :
    Ring (EndAdd G) where
  one := .ofMul (𝟙 _)
  mul f g := .ofMul (Additive.toMul g ≫ Additive.toMul f)
  one_mul f := by
    change Additive.ofMul (Additive.toMul f ≫ 𝟙 _) = f
    simp
  mul_one f := by
    change Additive.ofMul (𝟙 _ ≫ Additive.toMul f) = f
    simp
  mul_assoc f g h := by
    change Additive.ofMul (Additive.toMul h ≫ Additive.toMul g ≫ Additive.toMul f) =
      Additive.ofMul ((Additive.toMul h ≫ Additive.toMul g) ≫ Additive.toMul f)
    simp [Category.assoc]
  zero_mul f := by
    change Additive.ofMul (Additive.toMul f ≫ (1 : G.toGrp ⟶ G.toGrp)) = 0
    congr 1
    exact MonObj.comp_one (M := G.toGrp) (Additive.toMul f)
  mul_zero f := by
    change Additive.ofMul ((1 : G.toGrp ⟶ G.toGrp) ≫ Additive.toMul f) = 0
    congr 1
    exact MonObj.one_comp (M := G.toGrp) (N := G.toGrp) (Additive.toMul f)
  left_distrib f g h := by
    -- f * (g + h) = f * g + f * h
    change Additive.ofMul ((Additive.toMul g * Additive.toMul h) ≫ Additive.toMul f) =
      (Additive.ofMul (Additive.toMul g ≫ Additive.toMul f) +
        Additive.ofMul (Additive.toMul h ≫ Additive.toMul f))
    have : (Additive.toMul g * Additive.toMul h) ≫ Additive.toMul f =
        (Additive.toMul g ≫ Additive.toMul f) * (Additive.toMul h ≫ Additive.toMul f) := by
      exact MonObj.mul_comp (M := G.toGrp) (N := G.toGrp)
        (Additive.toMul g) (Additive.toMul h) (Additive.toMul f)
    simp [this]
  right_distrib f g h := by
    -- (f + g) * h = f * h + g * h
    change Additive.ofMul (Additive.toMul h ≫ (Additive.toMul f * Additive.toMul g)) =
      (Additive.ofMul (Additive.toMul h ≫ Additive.toMul f) +
        Additive.ofMul (Additive.toMul h ≫ Additive.toMul g))
    have : Additive.toMul h ≫ (Additive.toMul f * Additive.toMul g) =
        (Additive.toMul h ≫ Additive.toMul f) * (Additive.toMul h ≫ Additive.toMul g) := by
      exact MonObj.comp_mul (M := G.toGrp)
        (Additive.toMul h) (Additive.toMul f) (Additive.toMul g)
    simp [this]

/-- Does every smooth connected commutative algebraic group over an
algebraically closed field have a left- and right-Noetherian endomorphism
ring? -/
theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (G : CommGrp (Over (Spec (.of K)))),
      LocallyOfFiniteType G.X.hom →
        QuasiCompact G.X.hom →
          Smooth G.X.hom →
            ConnectedSpace G.X.left →
              IsNoetherianRing (EndAdd G) ∧
                IsNoetherianRing (EndAdd G)ᵐᵒᵖ := by
  sorry

end

end OMA.S_mo_298614
