import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# An independent-set formula for the Tutte polynomial

Source: https://mathoverflow.net/questions/310191 (GA316).
The question asks for an expression for the Tutte polynomial in terms of
the independent sets. Gordon Royle observed that the independent two-sets
recover every nonedge. The statement below gives an explicit expression
using only those two-sets, by applying the Fortuin–Kasteleyn identity.
See also Alan D. Sokal, https://arxiv.org/abs/math/0503607.

For q colors and indeterminate v, sum (1+v) to the number of monochromatic
pairs missing from the independent sets, over all colorings. This equals
the random-cluster polynomial at q,v. The values for all natural q
determine the bivariate polynomial, hence the usual Tutte polynomial.
-/

namespace OMA.S_mo_310191

open scoped BigOperators

/-- Store each edge as an increasing pair. -/
noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- The input from the independent-set family is membership for two-element sets. -/
def independent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

noncomputable def monochromaticNonIndependentPairs {n q : ℕ}
    (G : SimpleGraph (Fin n)) (c : Fin n → Fin q) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e =>
    e.1 < e.2 ∧ ¬ independent G {e.1, e.2} ∧ c e.1 = c e.2

/-- Components of the spanning subgraph, so isolated vertices are included. -/
def edgeGraph {n : ℕ} (F : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ F

/-- The random-cluster form of the Tutte polynomial, evaluated at q and v. -/
noncomputable def randomCluster {n : ℕ} {R : Type*} [CommSemiring R]
    (G : SimpleGraph (Fin n)) (q : ℕ) (v : R) : R :=
  ∑ F ∈ (edges G).powerset, (q : R) ^ Nat.card (edgeGraph F).ConnectedComponent * v ^ F.card

/-- An explicit Tutte formula whose right-hand side uses only independent pairs. -/
theorem main : ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (v : Polynomial ℤ),
    randomCluster G q v =
      ∑ c : Fin n → Fin q, (1 + v) ^ (monochromaticNonIndependentPairs G c).card := by
  sorry

end OMA.S_mo_310191
