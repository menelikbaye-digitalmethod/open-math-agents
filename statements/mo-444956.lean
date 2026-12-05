import Mathlib

/-! # Confusion about Turaev's description of G-bundles on the cylinder and pairs of pants
https://mathoverflow.net/questions/444956

We use the marked fundamental groupoid model of maps to a K(G,1): the
marked annular groupoid has objects the two ends and arrows i → j classified
by their integer winding (using the vertical arc to identify the origins).
The target BG is the one-object groupoid. A functor is thus just the arrow
map below; homotopies fixing both marks allow no change of frame there.
In particular the zero-winding arrow between distinct objects has image a
loop at the unique target object. Multiplication here is in traversal order.
-/
namespace OMA.S_mo_444956
structure MarkedMap (G : Type*) [Group G] where
  mon : Bool → Bool → ℤ → G
  id_mon : ∀ i, mon i i 0 = 1
  comp_mon : ∀ i j k m n, mon i k (m+n) = mon i j m * mon j k n

theorem main : ∀ (G : Type*) [Group G] [Finite G],
    Function.Bijective (fun F : MarkedMap G => (F.mon false false 1, F.mon false true 0)) ∧
    ∀ F : MarkedMap G, F.mon true true 1 = (F.mon false true 0)⁻¹ * F.mon false false 1 * F.mon false true 0 := by sorry
end OMA.S_mo_444956
