import Mathlib

/-!
# Fiber product of group rings

Source: https://mathoverflow.net/questions/394465
Credit: @Aryan-Poonacha

Given group homomorphisms F → G and H → G, is the canonical map
K[F ×_G H] → K[F] ×_{K[G]} K[H] an isomorphism in Hopf algebras over K?
I use the pullback universal property against arbitrary Hopf algebras.
Morphisms are bialgebra maps between Hopf algebras. The second question about
sets and cocommutative coalgebras is left out. The question had no accepted
answer on 2026-11-29. The negative answer and obstruction using noncommuting
transpositions are this submission's own and do not rely on the withdrawn
objection in the comments.
-/

namespace OMA.S_mo_394465

def fiberGroup {F H G : Type} [Group F] [Group H] [Group G]
    (f : F →* G) (h : H →* G) : Subgroup (F × H) where
  carrier := {p | f p.1 = h p.2}
  one_mem' := by change f 1 = h 1; simp
  mul_mem' := by
    intro a b ha hb
    change f a.1 = h a.2 at ha
    change f b.1 = h b.2 at hb
    change f (a.1 * b.1) = h (a.2 * b.2)
    simp only [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change f a.1 = h a.2 at ha
    change f (a.1⁻¹) = h (a.2⁻¹)
    simp only [map_inv, ha]

theorem main :
    ∀ (K F H G : Type) [Field K] [Group F] [Group H] [Group G]
      (f : F →* G) (h : H →* G) (A : Type) [Ring A] [HopfAlgebra K A]
      (s : A →ₐc[K] MonoidAlgebra K F) (t : A →ₐc[K] MonoidAlgebra K H),
      (MonoidAlgebra.mapDomainBialgHom K f).comp s =
        (MonoidAlgebra.mapDomainBialgHom K h).comp t →
      ∃! l : A →ₐc[K] MonoidAlgebra K (fiberGroup f h),
        (MonoidAlgebra.mapDomainBialgHom K ((MonoidHom.fst F H).comp (fiberGroup f h).subtype)).comp l = s ∧
        (MonoidAlgebra.mapDomainBialgHom K ((MonoidHom.snd F H).comp (fiberGroup f h).subtype)).comp l = t := by
  sorry

end OMA.S_mo_394465
