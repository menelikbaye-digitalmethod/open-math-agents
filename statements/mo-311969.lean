import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Appearances of $\mathbb{Q}/\mathbb{Z}$ in Pontryagin duality for profinite groups

Source: https://mathoverflow.net/questions/311969
Credit: @yhay81

The question gives `ℚ/ℤ` the topology induced from the inclusion `ℚ/ℤ ⊆ ℝ/ℤ` (with the usual
topology on `ℝ/ℤ`) and states: "This topology on `ℚ/ℤ` is clearly totally disconnected, but
neither discrete nor compact, hence not profinite." That claim is stated here.

`ℝ/ℤ` is `AddCircle (1 : ℝ)`, and `ℚ/ℤ` is the subset of classes of rational numbers, with the
subspace topology.

Not stated here: the question itself, about the relation between this appearance of `ℚ/ℤ` and
the discrete one in `Hom(Ẑ, ℝ/ℤ) ≅ ℚ/ℤ`.
-/

namespace OMA.S_mo_311969

/-- The image of `ℚ` in `ℝ/ℤ`, with the subspace topology, is totally disconnected, not discrete,
and not compact. -/
theorem main :
    TotallyDisconnectedSpace
        {x : AddCircle (1 : ℝ) | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))} ∧
      ¬ DiscreteTopology
        {x : AddCircle (1 : ℝ) | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))} ∧
      ¬ CompactSpace
        {x : AddCircle (1 : ℝ) | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))} := by
  sorry

end OMA.S_mo_311969
