import Mathlib

/-!
# Product of partial orders

Source: https://mathoverflow.net/questions/221131
Credit: @zarnab222-dev

For a partial order P on a set S the source orders S x S by the direct product of P and its converse,
(v,w) <= (x,y) when v <= x in P and w <= y in the converse of P (that is y <= w), and states:
it can be easily proved that a restriction of this partial ordering to the pairs present in P provides
an inclusion order on the intervals of P.
This states that claim for every partial order: for pairs (v,w) and (x,y) of P (v <= w and x <= y),
(v,w) <= (x,y) in the product of S with its order dual (Mathlib's product order on S times the order
dual of S) holds exactly when the interval [x,y] is contained in the interval [v,w]. So the restricted
order is inclusion of intervals, with larger pairs corresponding to smaller intervals.
-/

namespace OMA.S_mo_221131

theorem main : ∀ (S : Type) [PartialOrder S] (v w x y : S), v ≤ w → x ≤ y →
    (((v, OrderDual.toDual w) : S × Sᵒᵈ) ≤ (x, OrderDual.toDual y) ↔ Set.Icc x y ⊆ Set.Icc v w) := by
  sorry

end OMA.S_mo_221131
