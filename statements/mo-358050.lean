import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Radical

/-!
# MathOverflow 358050

Let `G` be a finite group and `k` a field such that `char(k)` divides `|G|`.
Show that `dim_k Z(k[G] / rad(k[G])) < dim_k Z(k[G])`.
-/

namespace OMA.S_mo_358050

theorem main :
    ∀ (k : Type) (G : Type) [Field k] [Group G] [Fintype G],
      ringChar k ∣ Fintype.card G →
      Module.finrank k
          (Subalgebra.center k (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) <
        Module.finrank k (Subalgebra.center k (MonoidAlgebra k G)) := by
  sorry

end OMA.S_mo_358050
