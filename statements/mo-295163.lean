import Mathlib.ModelTheory.Definability
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Closed and bounded intervals of definably complete ordered groups

Source: https://mathoverflow.net/questions/295163

We use the order topology and first-order definability with parameters. The first-order
language may be any expansion of the ordered abelian group language. We characterize this
by requiring the addition graph and the strict order to be definable, so languages using
functions and their equivalent relational presentations are both included.
Definable completeness means that every nonempty definable set bounded above has a
least upper bound. A pseudo-finite set is a definable closed, order-bounded, discrete set.
The definable cover is a binary relation whose fibers are open subsets indexed by group
elements. Definable compactness requires a pseudo-finite set of indices covering the
whole interval.
-/

namespace OMA.S_mo_295163

open FirstOrder

/-- The language defines the ordered group operations and order. Zero and negation are
definable from the addition graph. -/
def OrderedGroupDefinable (G : Type*) [AddCommGroup G] [LinearOrder G]
    (L : Language) [L.Structure G] : Prop :=
  (Set.univ : Set G).Definable L {v : Fin 3 → G | v 0 + v 1 = v 2} ∧
  (Set.univ : Set G).Definable₂ L {p : G × G | p.1 < p.2}

/-- Every nonempty definable subset that is bounded above has a supremum in the group. -/
def DefinablyComplete (G : Type*) [LinearOrder G] (L : Language) [L.Structure G] : Prop :=
  ∀ s : Set G, (Set.univ : Set G).Definable₁ L s → s.Nonempty → BddAbove s →
    ∃ x, IsLUB s x

/-- The definable sets of indices allowed for a subcover. -/
def PseudoFinite {G : Type*} [LinearOrder G] [TopologicalSpace G]
    (L : Language) [L.Structure G] (s : Set G) : Prop :=
  (Set.univ : Set G).Definable₁ L s ∧ IsClosed s ∧ BddBelow s ∧ BddAbove s ∧ IsDiscrete s

/-- Every definable open cover admits a subcover with a pseudo-finite set of indices. -/
def DefinablyCompact {G : Type*} [LinearOrder G] [TopologicalSpace G]
    (L : Language) [L.Structure G] (s : Set G) : Prop :=
  ∀ U : Set (G × G), (Set.univ : Set G).Definable₂ L U →
    (∀ a : G, IsOpen {x : G | (a, x) ∈ U}) →
    (∀ x ∈ s, ∃ a : G, (a, x) ∈ U) →
    ∃ P : Set G, PseudoFinite L P ∧ ∀ x ∈ s, ∃ a ∈ P, (a, x) ∈ U

/-- Are all closed, bounded intervals in definably complete ordered abelian groups
definably compact? -/
theorem main :
    ∀ (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
      [TopologicalSpace G] [OrderTopology G] (L : Language) [L.Structure G],
      OrderedGroupDefinable G L → DefinablyComplete G L →
      ∀ a b : G, DefinablyCompact L (Set.Icc a b) := by
  sorry

end OMA.S_mo_295163
