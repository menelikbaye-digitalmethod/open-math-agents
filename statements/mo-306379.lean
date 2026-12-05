import Mathlib

namespace OMA.S_mo_306379

open scoped Classical

def EdgeRel {V E : Type} (u v : E → V) (A : Finset E) (x y : V) : Prop :=
  ∃ e ∈ A, u e = x ∧ v e = y

noncomputable def components {V E : Type} (u v : E → V) (A : Finset E) : ℕ :=
  Nat.card (Quot (EdgeRel u v A))

noncomputable def connectedSpans {V E : Type} [Fintype E] (u v : E → V) : ℕ :=
  ((Finset.univ : Finset (Finset E)).filter (fun A => components u v A = 1)).card

noncomputable def tutte32 {V E : Type} [Fintype E] (u v : E → V) : ℕ :=
  ∑ A : Finset E, 2 ^ (components u v A - components u v Finset.univ)

theorem main : ∀ (V E : Type) [Fintype V] [Nonempty V] [Fintype E] (u v : E → V),
    let C := connectedSpans u v
    let k := components u v Finset.univ
    (∑ A : Finset E, 2 ^ components u v A) % 4 = (2 * C) % 4 ∧
      C % 2 = if k = 1 then tutte32 u v % 2 else 0 := by
  sorry

end OMA.S_mo_306379
