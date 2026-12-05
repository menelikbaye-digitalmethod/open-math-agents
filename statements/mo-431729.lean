import Mathlib

/-!
# Topology of the Malcev-Neumann group ring

Source: https://mathoverflow.net/questions/431729
Credit: @xor2k

The question reads:
  For a ring R and a group G the group ring R[G] consist of maps from G to R with finite
  support. It was shown that if the group is fully ordered them this ring can be embedded in a
  division ring R[[G]] that generalises the previous construction by allowing infinite but
  well-founded support. I would like to construct a topology on R[[G]] that is compatible with
  the ring structure such that R[G] is a dense subring. [...]
  Consider as a fundamental neighborhood of zero the following family of sets:
    B_x = { r in R[[G]] | for all y in supp(r), x <= y }
  i.e. sets where there is a minimum possible element in the support.
  Clearly R[G] is a dense subset for this topology as it will intersect each set in the basis.
  But is this topology compatible with the ring structure?

What is stated: the side claim of the asker that R[G] is dense in R[[G]] for the topology with
fundamental neighborhoods of zero B_x, on which the construction the asker wants rests. The
final question (whether this topology is compatible with the ring structure) is not stated.

Reading choices:
* R[[G]] is Mathlib's `HahnSeries G R` for a linearly ordered abelian group G (for a linear
  order, partially well-ordered support is the same as well-founded support); the group ring
  R[G] is the set of Hahn series with finite support. The question allows nonabelian ordered
  groups; Mathlib's Hahn series need a commutative group, so the claim is stated for abelian
  ordered groups only, which is a special case of the asker's claim.
* Dense: every neighborhood r + B_x of every point r meets R[G], that is, for every r and
  every x there is a finitely supported p with every element of the support of r - p at
  least x.
-/

namespace OMA.S_mo_431729

/-- The group ring (Hahn series of finite support) is dense in the Hahn series ring for the
topology whose fundamental neighborhoods of a point `r` are the sets `r + B_x`. -/
theorem main :
    ∀ (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (R : Type) [Ring R]
      (r : HahnSeries G R) (x : G),
      ∃ p : HahnSeries G R, p.support.Finite ∧ ∀ y ∈ (r - p).support, x ≤ y := by
  sorry

end OMA.S_mo_431729
