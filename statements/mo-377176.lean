import Mathlib

/-!
Source: https://mathoverflow.net/questions/377176
Credit: @joaonevess

The question asks:
Let $\imath\colon M\to M'$ be a cofibration of topological monoids and
let $N$ be another topological monoid (cofibrant, if necessary). Is it true
that the map $\imath\times\mathrm{id}_N\colon M\times N\to M'\times N$
is still a cofibration?

The sole answer gives the counterexample using the unit map into the
discrete additive monoid of natural numbers and evaluation at zero on paths
in the real Heisenberg group. The square is transposed by swapping product
factors so that it tests the product in the order used by the question.

Topological monoids have continuous multiplication. Maps are continuous
unital monoid homomorphisms, and products use the product topology.
We use the lifting characterization of the transferred Quillen structure.
Its acyclic fibrations are the maps whose underlying continuous maps lift
against every inclusion of the boundary of a disk into the disk, including
the empty boundary of the zero-dimensional disk. Cofibrations lift against
these acyclic fibrations in topological monoids. Cofibrancy is the
cofibration condition for the map from the one-element monoid. The
statement gives N the optional cofibrancy hypothesis, as the counterexample
then refutes both versions. The same example refutes the parenthetical
pushout-product axiom by taking the other cofibration to be the unit map
into N.

The disk lifts, the cofibrancy of the discrete monoid, and the failed lift
in the example were checked in Lean in the scratch proof.
-/

namespace OMA.S_mo_377176

open scoped Topology

abbrev Disk (n : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
abbrev Boundary (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

def inclusion (n : ℕ) : C(Boundary n, Disk n) where
  toFun x := ⟨x.val, Metric.sphere_subset_closedBall x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def AcyclicFibration {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Monoid X] [Monoid Y] (p : X →ₜ* Y) : Prop :=
  ∀ (n : ℕ) (u : C(Boundary n, X)) (v : C(Disk n, Y)),
    p.toContinuousMap.comp u = v.comp (inclusion n) →
    ∃ l : C(Disk n, X), l.comp (inclusion n) = u ∧ p.toContinuousMap.comp l = v

def Cofibration {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    [Monoid M] [Monoid M'] (i : M →ₜ* M') : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [Monoid X] [Monoid Y] [ContinuousMul X] [ContinuousMul Y]
    (p : X →ₜ* Y), AcyclicFibration p →
    ∀ (u : M →ₜ* X) (v : M' →ₜ* Y), p.comp u = v.comp i →
    ∃ l : M' →ₜ* X, l.comp i = u ∧ p.comp l = v

def Cofibrant (N : Type) [TopologicalSpace N] [Monoid N] : Prop :=
  Cofibration (1 : PUnit →ₜ* N)

theorem main :
    ∀ (M M' N : Type) [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
      [Monoid M] [Monoid M'] [Monoid N]
      [ContinuousMul M] [ContinuousMul M'] [ContinuousMul N]
      (i : M →ₜ* M'), Cofibration i → Cofibrant N →
        Cofibration (i.prodMap (ContinuousMonoidHom.id N)) := by
  sorry

end OMA.S_mo_377176

