import Mathlib
/-! # Dual Clifford module
https://mathoverflow.net/questions/433281

The proposed isomorphism of the two duals, with the reversion-twisted actions written as an intertwining identity. -/
namespace OMA.S_mo_433281

theorem main : ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) (M : Type) [AddCommGroup M] [Module k M]
    [Module (CliffordAlgebra Q) M] [IsScalarTower k (CliffordAlgebra Q) M],
    ∃ e : Module.Dual k M ≃ₗ[k] (M →ₗ[CliffordAlgebra Q] CliffordAlgebra Q),
      ∀ (g : CliffordAlgebra Q) (f : Module.Dual k M) (x : M),
        e (f.comp (Algebra.lsmul k k M (CliffordAlgebra.reverse g))) x =
          e f x * CliffordAlgebra.reverse g := by sorry
end OMA.S_mo_433281
