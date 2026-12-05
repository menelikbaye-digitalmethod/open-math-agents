import Mathlib

namespace OMA.S_mo_103811

open Set Cardinal FirstOrder
open scoped FirstOrder

def automorphisms (L : Language) (M : Type*) [L.Structure M] : Set (M → M) :=
  Set.range (fun g : M ≃[L] M => (g : M → M))

theorem main : ∀ (L : Language) (M : Type*) [L.Structure M]
    [TopologicalSpace M] [DiscreteTopology M],
    ℵ₀ < #M → (#M).ord.cof = ℵ₀ →
    let G := automorphisms L M
    let boundary := closure G \ G
    Order.succ (#M) ≤ #boundary →
    (Order.succ (#M) ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ #G)) ∧ ((#M).IsStrongLimit → #M ≤ #G) := by
  sorry

end OMA.S_mo_103811
