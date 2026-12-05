import Mathlib

/-!
# Around Chertanov's problem

Source: https://mathoverflow.net/questions/489665

All spaces are Hausdorff. A space is ccc if every family of pairwise disjoint nonempty open sets is
countable, and radial if every point in the closure of a set `A` is the limit of a transfinite
sequence of points of `A`. Chertanov asked whether there is a compact ccc radial space that is not
Fréchet-Urysohn; Dow proved that consistently every compact separable radial space is
Fréchet-Urysohn. Compact ccc radial non-separable spaces exist consistently: a compact Suslin line
(from a Suslin tree), Bell's first-countable example from CH, and the ccc non-separable Corson
compactum of Argyros, Mercourakis and Negrepontis. A compact ccc non-separable space that is
first-countable or Corson exists exactly when `MA_{ω_1}` fails, so a ZFC example has to be of
another kind.

Question: is there, in ZFC, a compact ccc radial space that is not separable? `main` states that
such a space exists under the ambient set theory. Its negation says that every compact ccc radial
Hausdorff space is separable. A model of ZFC satisfying the negation would rule out a ZFC proof of
existence, assuming consistency.

Formalization: compact Hausdorff is `CompactSpace X` and `T2Space X`. A transfinite sequence is a
map `f : ι → X` from a nonempty well-ordered type `ι`; it converges to `x` when it tends to `x`
along `atTop`, that is, for every neighbourhood `U` of `x` there is `β` with `f α ∈ U` for all
`α ≥ β`. Every well-order is isomorphic to an ordinal, so this is the usual notion. Spaces range
over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_489665

open Filter Topology

def IsCCC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) → S.PairwiseDisjoint id → S.Countable

def IsRadial (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (x : X), x ∈ closure A →
    ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : Nonempty ι) (f : ι → X),
      (∀ i, f i ∈ A) ∧ Tendsto f atTop (𝓝 x)

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧ IsCCC X ∧
    IsRadial X ∧ ¬ TopologicalSpace.SeparableSpace X := by
  sorry

end OMA.S_mo_489665
