import Mathlib

/-!
# Invariants of Binomial Edge Ideals via Linear Programs

Adam LaClair, https://arxiv.org/abs/2304.13299, Conjecture 1.3(1), the
equality of the log canonical threshold of the binomial edge ideal and the
rational fractional path packing optimum.

The two sides below use the following descriptions. In each, m is a common
positive denominator, a records vertex weights, and D is a multiset of
nonempty subsets of vertices. Multiplicity in D gives the subset weight.

* Linear programming duality identifies the packing optimum with the
  infimum over Covers. A vertex has cost 2 and a subset A has cost |A| - 1.
  The constraint for ij is a_i + a_j + the multiplicity of subsets
  containing i and j >= m. Every rational feasible dual solution has a common
  denominator. Including singletons has zero cost and does not cover edges.

* For the log canonical threshold, use Mustaţă's jet-scheme formula
  (https://arxiv.org/abs/math/0102201). For m >= 1 take the jet scheme defined
  by X_i Y_j - X_j Y_i = 0 modulo t^m for all edges ij. The threshold is the
  infimum of the codimension of this jet scheme divided by m. Homogeneity
  makes this also the threshold at the homogeneous maximal ideal.

  Here is the codimension calculation. The same shear X -> X + cY in all
  columns preserves the minors. Among |V| + 1 choices of c, one ensures
  ord(X_i) = min(ord(X_i), ord(Y_i)) for all columns, since each nonzero
  column precludes at most one choice. Write a_i for this order, capped at m.
  On a stratum with fixed a, nonzero columns can be parametrized as
  (t^a_i u_i, t^a_i u_i z_i), with u_i a unit and u_i and z_i taken modulo
  t^(m-a_i). Zero columns have a_i = m and no parameters. These order
  conditions cost 2 * sum a_i in codimension.

  For digit k of z, beginning at k = 0, the edge ij requires equality of its
  two digits exactly when k < m - a_i - a_j. The required equalities on
  each digit are the connected components of that level's edge set. All
  vertices of a nonsingleton component have that digit. Each component A
  costs |A| - 1. The edge sets shrink as k increases, so their components form
  a laminar multiset. This yields a feasible laminar cover with exactly the
  codimension of the stratum.

  Conversely, take any feasible laminar cover and cap each a_i at m. Organize
  the subsets by inclusion, putting repeated copies on consecutive levels.
  For each subset tie the available digits of its vertices at that level,
  starting with the maximal subsets at digit zero. The subsets containing
  the endpoints of any edge occupy the consecutive levels from zero along
  one chain. The cover constraint therefore enforces all required digit
  equalities. Each subset costs at most |A| - 1, including when some vertices
  have no digit at that level. This constructs a jet stratum with
  codimension at most the proposed cost. Taking both infima gives the
  laminar-cover formula used below.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2304_13299

open Multiset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Clusters (V : Type) := Multiset (Finset V)

def laminar (D : Clusters V) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def coverCount (D : Clusters V) (i j : V) : ℕ :=
  (D.filter fun A => i ∈ A ∧ j ∈ A).card

def clusterCost (D : Clusters V) : ℕ :=
  (D.map fun A => A.card - 1).sum

def Covers (G : SimpleGraph V) (m : ℕ) (a : V → ℕ) (D : Clusters V) : Prop :=
  (∀ A ∈ D, A.Nonempty) ∧
  ∀ i j, G.Adj i j → m ≤ a i + a j + coverCount D i j

def price (m : ℕ) (a : V → ℕ) (D : Clusters V) : ℝ :=
  ((2 * ∑ i, a i : ℕ) + clusterCost D : ℕ) / (m : ℝ)

def packingOptimum (G : SimpleGraph V) : ℝ :=
  sInf {s | ∃ (m : ℕ) (a : V → ℕ) (D : Clusters V),
     0 < m ∧ Covers G m a D ∧ s = price m a D}

def logCanonicalThreshold (G : SimpleGraph V) : ℝ :=
  sInf {s | ∃ (m : ℕ) (a : V → ℕ) (D : Clusters V),
     0 < m ∧ Covers G m a D ∧ laminar D ∧ s = price m a D}

theorem main : ∀ G : SimpleGraph V, logCanonicalThreshold G = packingOptimum G := by sorry
end

end OMA.S_arxiv_2304_13299
