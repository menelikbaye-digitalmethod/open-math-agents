import Mathlib

/-!
# A path in an orbit space with no continuous lift

Igor Belegradek asks for an action on a metrizable space with closed orbits
such that some path in the orbit space has no continuous lift to the space.
Source: https://mathoverflow.net/questions/358376
Credit: @pil1
-/

namespace OMA.S_mo_358376

theorem main :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : TopologicalSpace X) (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousSMul G X),
      (∀ x : X, IsClosed (MulAction.orbit G x)) ∧
      ∃ p : C(unitInterval, Quotient (MulAction.orbitRel G X)),
        ¬ ∃ lift : C(unitInterval, X),
          ∀ t, Quotient.mk (MulAction.orbitRel G X) (lift t) = p t := by
  sorry

end OMA.S_mo_358376
