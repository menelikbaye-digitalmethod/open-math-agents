import Mathlib

/-!
# A question on periodic points and recurrent points

Source: https://mathoverflow.net/questions/179576
Credit: @yhay81

The question quotes the definitions of the book *Dynamical systems and semisimple groups: an
introduction*. Let `G` be a topological group acting continuously on a topological space `X`.

* A point `x` is *periodic* if `G / G_x` is compact, where `G_x` is the stabilizer of `x`.
* A point `x` is *recurrent* if for each neighbourhood `U` of `x` and each compact `K ⊆ G`
  there is `g` outside `K` with `g x ∈ U`.

According to the book, periodic points are recurrent, and the question asks why this holds.
That claim, with exactly these definitions and no further assumption on `G` or `X`, is stated
here as `main`. `G / G_x` carries the quotient topology.

Not stated here: the second part of the question, on the equivalence with other definitions of
periodic and recurrent points phrased with syndetic sets (the source does not give them).
-/

namespace OMA.S_mo_179576

/-- `x` is periodic: the coset space `G / G_x` of the stabilizer is compact. -/
def IsPeriodicPoint (G : Type) {X : Type} [Group G] [TopologicalSpace G] [MulAction G X]
    (x : X) : Prop :=
  CompactSpace (G ⧸ MulAction.stabilizer G x)

/-- `x` is recurrent: for every neighbourhood `U` of `x` and every compact `K ⊆ G` some `g ∉ K`
moves `x` into `U`. -/
def IsRecurrentPoint (G : Type) {X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] (x : X) : Prop :=
  ∀ U ∈ nhds x, ∀ K : Set G, IsCompact K → ∃ g : G, g ∉ K ∧ g • x ∈ U

/-- Periodic points are recurrent. -/
theorem main :
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
      [MulAction G X] [ContinuousSMul G X] (x : X),
      IsPeriodicPoint G x → IsRecurrentPoint G x := by
  sorry

end OMA.S_mo_179576
