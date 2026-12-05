import Mathlib

/-! # Intersection of certain parabolic subgroups in G
Source: https://mathoverflow.net/questions/423901 -/

namespace OMA.S_mo_423901

/-- We use only the following group-theoretic data of the parabolics: they are
proper subgroups, and together they generate `G` (opposite parabolics contain
opposite Borels, which generate the group). We allow any involution conjugating
the two, in particular the specified lift of the longest Weyl element. The
conclusion is emptiness, so there is no nonempty affine variety dimension
(the empty-set dimension is `-1` or `-∞`, according to convention). -/
theorem main : ∀ {G : Type*} [Group G] (Pminus Pplus : Subgroup G) (w : G),
    Pplus ≠ ⊤ → Pminus ⊔ Pplus = ⊤ → w⁻¹ = w →
    (∀ g : G, g ∈ Pplus ↔ ∃ p ∈ Pminus, w * p * w = g) →
    (Pplus : Set G) ∩ (fun p : G => w * p) '' (Pminus : Set G) = ∅ := by
  sorry

end OMA.S_mo_423901
