import Mathlib

namespace OMA.S_mo_379487

/--
# Vanishing of Clebsch–Gordan coefficients

Source: https://mathoverflow.net/questions/379487

Central-character selection rule: if the central character of a proposed
constituent differs from the product of those of the two tensor factors,
its intertwiner space into the tensor product is zero. For irreducible
complex representations of a compact group this says that its
Clebsch–Gordan multiplicity is zero. We state the stronger algebraic rule
for any representations equipped with central characters; compactness,
continuity and irreducibility are not needed for this implication.
-/
theorem main : ∀ (K G V W U : Type*) [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]
    (ρV : Representation K G V) (ρW : Representation K G W)
    (ρU : Representation K G U)
    (χV χW χU : Subgroup.center G →* Kˣ),
    (∀ (z : Subgroup.center G) v, ρV z.val v = (χV z : K) • v) →
    (∀ (z : Subgroup.center G) w, ρW z.val w = (χW z : K) • w) →
    (∀ (z : Subgroup.center G) u, ρU z.val u = (χU z : K) • u) →
    (∃ z, χU z ≠ χV z * χW z) →
    ∀ f : U →ₗ[K] TensorProduct K V W,
      (∀ g u, f (ρU g u) = (ρV.tprod ρW) g (f u)) → f = 0 := by
  sorry

end OMA.S_mo_379487
