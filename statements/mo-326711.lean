import Mathlib

/-!
# The diagonal orbit attached to an intersection of subgroups

Source: https://mathoverflow.net/questions/326711
Credit: @NicholasWierenga

The space G divided by the common stabilizer parametrizes the diagonal
orbit of a tuple of points in homogeneous spaces. At the tuple of identity
cosets the common stabilizer is the intersection of the given subgroups.
The statement includes arbitrary translated cosets and the condition for
a product of two homogeneous spaces to be a single orbit.

For parabolic subgroups this is the orbit construction on a multiple
flag variety. See Magyar, Weyman and Zelevinsky,
Multiple Flag Varieties of Finite Type, https://arxiv.org/abs/math/9805067.
-/

namespace OMA.S_mo_326711

open Set

universe u v

/-- The tuple represented by chosen elements of the group. -/
def tuplePoint {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G)
    (x : ι → G) : ∀ i, G ⧸ H i :=
  fun i => QuotientGroup.mk (x i)

/-- The intersection of the conjugated subgroups x(i) H(i) x(i)⁻¹. -/
def commonStabilizer {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G)
    (x : ι → G) : Subgroup G :=
  ⨅ i, (H i).comap ((MulAut.conj (x i)).symm.toMonoidHom)

/-- The pair of identity cosets for two subgroups. -/
def identityPair {G : Type u} [Group G] (H K : Subgroup G) : (G ⧸ H) × (G ⧸ K) :=
  (QuotientGroup.mk 1, QuotientGroup.mk 1)

theorem main :
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (ι : Type v) (H : ι → Subgroup G) (x : ι → G),
      ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
        Continuous e ∧
        (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
        ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G),
      (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
        ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g) := by
  sorry

end OMA.S_mo_326711
