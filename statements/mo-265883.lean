import Mathlib

/-!
# Is "factoring through a dendrite loop" preserved under deletion?

Source: https://mathoverflow.net/questions/265883
-- Credit: @max-otc

Claim (asked by Paul Fabel, refuted by the answer): if both a path `α : [0,1] → l₂` and the
concatenated path `α * β` factor through dendrite loops, then `β` factors through a dendrite loop.

Definitions:
* A dendrite is a compact, locally path connected, uniquely arcwise connected metric space.
  Unique arcwise connectedness: for any two distinct points there is exactly one arc
  (as a subset), where an arc is the image of a topological embedding of `[0,1]` whose
  endpoints are the two points.
* A path `α : [0,1] → l₂` factors through a dendrite loop if there are a dendrite `X`, a
  loop `γ : [0,1] → X` (`γ 0 = γ 1`) and a continuous `π : X → l₂` with `α = π ∘ γ`.

Reading: `l₂` is `lp (fun _ : ℕ => ℝ) 2`; paths `α`, `β` are continuous maps from
`unitInterval` with `α 1 = β 0` (so that the concatenation `α.trans β` is defined).
-/

namespace OMA.S_mo_265883

/-- The Hilbert space `l₂`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- Unique arcwise connectedness: any two distinct points are joined by exactly one arc
(as a subset). -/
def UniquelyArcwiseConnected (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y →
    ∃! S : Set X, ∃ e : unitInterval → X,
      Topology.IsEmbedding e ∧ e 0 = x ∧ e 1 = y ∧ Set.range e = S

/-- A map `f : [0,1] → l₂` factors through a dendrite loop. -/
def FactorsThroughDendriteLoop (f : unitInterval → L2) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : LocPathConnectedSpace X),
    UniquelyArcwiseConnected X ∧
    ∃ γ : C(unitInterval, X), γ 0 = γ 1 ∧
      ∃ π : C(X, L2), ∀ t, f t = π (γ t)

theorem main :
    ∀ (x y z : L2) (α : Path x y) (β : Path y z),
      FactorsThroughDendriteLoop (⇑α) →
      FactorsThroughDendriteLoop (⇑(α.trans β)) →
      FactorsThroughDendriteLoop (⇑β) := by
  sorry

end OMA.S_mo_265883
