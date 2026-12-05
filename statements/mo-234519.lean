import Mathlib

/-! Jordan Ellenberg (JSE), “Detecting a module for the free group algebra on a
finite quotient”, https://mathoverflow.net/q/234519 (2016). This is the
explicitly asked (5,6,7) detection question, not the general sufficiency or
finiteness questions. As Jason Starr clarified and the author confirmed, the
specialization is a right module: tensoring the presentation gives Q[G]/sQ[G]
where s=5[x]+6[y]+7[1]. This is nonzero exactly when s has no right inverse.
The two free generators are indexed by true and false respectively. -/
namespace OMA.S_mo_234519

theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : FreeGroup Bool →* G), Function.Surjective f ∧
    ¬ ∃ h : MonoidAlgebra ℚ G,
      (MonoidAlgebra.single (f (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7) * h = 1 := by sorry

end OMA.S_mo_234519
