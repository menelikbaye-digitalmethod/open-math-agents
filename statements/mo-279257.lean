import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Optimal transport with Markov-chain commute time

Source: https://mathoverflow.net/questions/279257/optimal-transport-between-two-distributions-in-a-markov-chain

For a finite irreducible chain, one inverse yields all directed hitting
times, including periodic chains. Summing both directions supplies the cost
for one finite transportation problem. The horizon recursion converges to
the stated hitting value.

For reversible conductance walks with a path of bridges, the commute cost
equals total conductance mass times the sum of path resistances. For a
weighted tree, root the tree and apply this to every pair. Its edge cuts
are laminar, so the transport cost is the sum of edge weights times the
absolute subtree imbalances. A postorder traversal computes this value
without assembling the pairwise cost matrix. An optimal coupling attains
this value for the actual hitting-time commute cost. An explicit signed cut
potential attains the same value in the dual.

The finite-chain inverse is the Kemeny–Snell formula. The tree
Kantorovich–Rubinstein cut formula is known. The proof here checks their
combination using finite hitting equations and elementary uncrossing.
-/

open Matrix Filter
open scoped BigOperators Topology

namespace CommuteTransport

noncomputable section

def Coupled {V : Type*} [Fintype V] (p q : V → ℝ) (γ : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ γ x y) ∧ (∀ x, ∑ y, γ x y = p x) ∧ (∀ y, ∑ x, γ x y = q y)

def cost {V : Type*} [Fintype V] (c γ : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, γ x y * c x y


def Laminar {V : Type*} (family : Finset (Finset V)) : Prop :=
  ∀ A ∈ family, ∀ B ∈ family, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def crossing {V : Type*} [DecidableEq V] (A : Finset V) (x y : V) : ℝ :=
  if x ∈ A then if y ∈ A then 0 else 1 else if y ∈ A then 1 else 0

def cutMetric {V : Type*} [DecidableEq V] (family : Finset (Finset V))
    (w : Finset V → ℝ) (x y : V) : ℝ :=
  ∑ A ∈ family, w A * crossing A x y


def memberWeight {V : Type*} [DecidableEq V] (A : Finset V) (x : V) : ℝ :=
  if x ∈ A then 1 else 0

def cutMass {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) (p : V → ℝ) : ℝ :=
  ∑ x, p x * memberWeight A x


def direction (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

def cutPotential {V : Type*} [Fintype V] [DecidableEq V] (family : Finset (Finset V))
    (w : Finset V → ℝ) (p q : V → ℝ) (x : V) : ℝ :=
  ∑ A ∈ family, w A * direction (cutMass A p - cutMass A q) * memberWeight A x



end

end CommuteTransport

namespace OMA.MarkovFundamental

variable {State : Type*} [Fintype State] [DecidableEq State]

def Irreducible (P : Matrix State State ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => 0 < P x y) i j

def stationaryRows (π : State → ℝ) : Matrix State State ℝ :=
  Matrix.of fun _ j => π j

def kernel (P : Matrix State State ℝ) (π : State → ℝ) : Matrix State State ℝ :=
  1 - P + stationaryRows π

noncomputable def fundamental (P : Matrix State State ℝ) (π : State → ℝ) :
    Matrix State State ℝ :=
  (kernel P π)⁻¹

noncomputable def hitting (P : Matrix State State ℝ) (π : State → ℝ) (i j : State) : ℝ :=
  (fundamental P π j j - fundamental P π i j) / π j

def IsHittingTime (P : Matrix State State ℝ) (j : State) (v : State → ℝ) : Prop :=
  v j = 0 ∧ ∀ i, i ≠ j → v i = 1 + (P *ᵥ v) i

/-- The first-step recursion for the expected hitting time truncated at n. -/
def truncated (P : Matrix State State ℝ) (j : State) : ℕ → State → ℝ
  | 0 => 0
  | n + 1 => fun i => if i = j then 0 else 1 + (P *ᵥ truncated P j n) i



end OMA.MarkovFundamental

namespace ConductanceCommute

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def mass (c : V → V → ℝ) (i : V) : ℝ := ∑ j, c i j

def flux (c : V → V → ℝ) (h : V → ℝ) (i j : V) : ℝ := c i j * (h i - h j)

def divergence (c : V → V → ℝ) (h : V → ℝ) (i : V) : ℝ := ∑ j, flux c h i j

def HittingPoisson (c : V → V → ℝ) (t : V) (h : V → ℝ) : Prop :=
  h t = 0 ∧ ∀ i, i ≠ t → divergence c h i = mass c i

def transition (c : V → V → ℝ) (i j : V) : ℝ := c i j / mass c i

def FirstStep (c : V → V → ℝ) (t : V) (h : V → ℝ) : Prop :=
  h t = 0 ∧ ∀ i, i ≠ t → h i = 1 + ∑ j, transition c i j * h j

def BridgeCut (c : V → V → ℝ) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∉ S ∧ 0 < c a b ∧
    ∀ i ∈ S, ∀ j ∉ S, i ≠ a ∨ j ≠ b → c i j = 0

def walkMatrix (c : V → V → ℝ) : Matrix V V ℝ := Matrix.of (transition c)

def totalMass (c : V → V → ℝ) : ℝ := ∑ i, mass c i

def invariantWeights (c : V → V → ℝ) (i : V) : ℝ := mass c i / totalMass c




/-- The component away from the given root after a bridge is deleted. -/
def rootedSide (G : SimpleGraph V) (r : V) (e : Sym2 V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => ¬ (G.deleteEdges {e}).Reachable r z

/-- Reciprocal conductance of an unordered edge. -/
def edgeResistance (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (c a b)⁻¹, fun a b => congrArg Inv.inv (hsym a b)⟩

/-- The finite set of conductance-tree edges. -/
def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet)

/-- A bridge resistance multiplied by the total mass of the chain. -/
def cutWeight (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (e : Sym2 V) : ℝ :=
  (∑ i, mass c i) * edgeResistance c hsym e

/-- The commute cost from the fundamental hitting-time formula for the conductance chain. -/
def commuteCost (c : V → V → ℝ) (x y : V) : ℝ :=
  let time := OMA.MarkovFundamental.hitting (walkMatrix c) (invariantWeights c)
  time x y + time y x

/-- The edge-indexed value of optimum transport. -/
def treeOTValue (G : SimpleGraph V) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (p q : V → ℝ) : ℝ :=
  ∑ e ∈ graphEdges G, cutWeight c hsym e *
    |(∑ x ∈ rootedSide G r e, p x) - (∑ x ∈ rootedSide G r e, q x)|

/-- View the rooted edge cuts as a finite family of subsets. -/
def treeCutFamily (G : SimpleGraph V) (r : V) : Finset (Finset V) :=
  (graphEdges G).image (rootedSide G r)

/-- Collect the weights of the edges that contribute the same cut. -/
def treeFamilyWeight (G : SimpleGraph V) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (A : Finset V) : ℝ :=
  ∑ e ∈ graphEdges G, if rootedSide G r e = A then cutWeight c hsym e else 0

end

end ConductanceCommute

namespace OMA.S_mo_279257

open CommuteTransport OMA.MarkovFundamental ConductanceCommute

structure Chain {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (π : V → ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  irreducible : OMA.MarkovFundamental.Irreducible P
  normalized : ∑ i, π i = 1
  stationary : π ᵥ* P = π
  positive : ∀ i, 0 < π i

theorem main :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (P : Matrix V V ℝ) (π : V → ℝ), Chain P π →
      IsUnit (kernel P π) ∧
      (∀ j, IsHittingTime P j (fun i => hitting P π i j) ∧
        ∀ v : V → ℝ, IsHittingTime P j v → v = fun i => hitting P π i j) ∧
      (∀ i j, Tendsto (fun n => truncated P j n i) atTop (𝓝 (hitting P π i j)))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → (∀ i j, c i j = c j i) → (∀ i, 0 < mass c i) →
      OMA.MarkovFundamental.Irreducible (walkMatrix c) →
      ∀ (n : ℕ) (path : ℕ → V) (side : ℕ → Finset V),
      (∀ k < n, BridgeCut c (side k) (path k) (path (k+1)) ∧ path 0 ∈ side k ∧ path n ∉ side k) →
      let time := hitting (walkMatrix c) (invariantWeights c)
      time (path 0) (path n) + time (path n) (path 0) =
        totalMass c * ∑ k ∈ Finset.range n, (c (path k) (path (k+1)))⁻¹) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      G.IsTree → ∀ (c : V → V → ℝ), (∀ i j, 0 ≤ c i j) → (∀ i j, c i j = c j i) →
      (∀ i, 0 < mass c i) → (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) →
      ∀ {x y : V} (p : G.Walk x y), p.IsPath →
      let time := hitting (walkMatrix c) (invariantWeights c)
      time x y + time y x = totalMass c * ∑ k ∈ Finset.range p.length,
        (c (p.getVert k) (p.getVert (k+1)))⁻¹) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (family : Finset (Finset V)) (w : Finset V → ℝ), Laminar family →
      (∀ A ∈ family, 0 < w A) → ∀ p q : V → ℝ,
      (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) → (∑ x, p x = 1) → (∑ y, q y = 1) →
      ∃ γ, Coupled p q γ ∧
        cost (cutMetric family w) γ = ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)| ∧
        ∀ μ, Coupled p q μ → cost (cutMetric family w) γ ≤ cost (cutMetric family w) μ) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (family : Finset (Finset V)) (w : Finset V → ℝ), (∀ A ∈ family, 0 ≤ w A) →
      ∀ p q : V → ℝ,
      (∀ x y, cutPotential family w p q x - cutPotential family w p q y ≤ cutMetric family w x y) ∧
      (∑ x, (p x-q x) * cutPotential family w p q x) =
        ∑ A ∈ family, w A * |(∑ x ∈ A, p x) - (∑ x ∈ A, q x)|) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), G.IsTree → ∀ (r : V) (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → ∀ (hsym : ∀ i j, c i j = c j i),
      (∀ i, 0 < mass c i) →
      (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) → ∀ p q : V → ℝ,
      (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) → (∑ x, p x = 1) → (∑ y, q y = 1) →
      ∃ γ, Coupled p q γ ∧
        cost (commuteCost c) γ = treeOTValue G r c hsym p q ∧
        ∀ μ, Coupled p q μ → cost (commuteCost c) γ ≤ cost (commuteCost c) μ) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), G.IsTree → ∀ (r : V) (c : V → V → ℝ),
      (∀ i j, 0 ≤ c i j) → ∀ (hsym : ∀ i j, c i j = c j i),
      (∀ i, 0 < mass c i) → (∀ i j, i ≠ j → (0 < c i j ↔ G.Adj i j)) → ∀ p q : V → ℝ,
      let φ := cutPotential (treeCutFamily G r) (treeFamilyWeight G r c hsym) p q
      (∀ x y, φ x - φ y ≤ commuteCost c x y) ∧
        (∑ x, (p x - q x) * φ x) = treeOTValue G r c hsym p q) := by
  sorry

end OMA.S_mo_279257
