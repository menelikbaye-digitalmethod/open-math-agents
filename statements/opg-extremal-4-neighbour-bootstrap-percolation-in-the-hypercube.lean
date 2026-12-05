import Mathlib

/-!
# Extremal 4-neighbour bootstrap percolation in the hypercube

Source: https://www.openproblemgarden.org/op/extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
Credit: @trnorga

The source asks: determine the smallest percolating set for the 4-neighbour
bootstrap process in the hypercube.  Its own words:

* the r-neighbour bootstrap process starts with an initial set of infected
  vertices in a graph and, at each step, a healthy vertex becomes infected if it
  has at least r infected neighbours;
* the initial set percolates if every vertex of the graph is eventually infected;
* m(G, r) denotes the smallest percolating set in G under the r-neighbour process;
* Q_d denotes the hypercube of dimension d.

The source states that the precise formula for m(Q_d, r) in terms of d is not
known for any fixed r >= 4.  The conjectured value for r = 4 is Conjecture 7.1 of
J. A. Noel, Optimal and Near-Optimal Constructions for Bootstrap Percolation in
Hypercubes, arXiv:2604.15534 (2026): for all d >= 4 with d != 5,

  m(Q_d, 4) = ceil (d (d^2 + 3 d + 14) / 24) + 1.

The case d = 5 is excluded because m(Q_5, 4) = 14 there, one more than the
formula gives (Morrison and Noel, exhaustive computer search).  Since the problem
asks for the value of m(Q_d, 4), this conjecture is the statement formalised
below; for natural numbers a the ceiling of a / 24 is `(a + 23) / 24`.
-/

namespace OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

variable {V : Type*} [Fintype V]

/-- The relation on 0-1 vectors of length d: `u` and `v` differ in exactly one
coordinate. -/
def DiffOne {d : ℕ} (u v : Fin d → Bool) : Prop :=
  ∃ i : Fin d, u i ≠ v i ∧ ∀ j : Fin d, j ≠ i → u j = v j

/-- The d-dimensional hypercube Q_d: its vertices are the 0-1 vectors of length d,
and two vertices are adjacent when they differ in exactly one coordinate (that is,
when their Hamming distance is one; `SimpleGraph.fromRel` symmetrizes the relation
and adds the condition that the two vertices are distinct, which `DiffOne` already
implies). -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) := SimpleGraph.fromRel (DiffOne (d := d))

/-- One step of the r-neighbour bootstrap process: every vertex that has at least
r infected neighbours becomes infected. -/
noncomputable def infectStep (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  A ∪ {v : V | r ≤ (G.neighborSet v ∩ A).ncard}

/-- The infected set after n steps of the r-neighbour bootstrap process started
from the initial infected set A. -/
noncomputable def infectIter (G : SimpleGraph V) (r : ℕ) (A : Set V) (n : ℕ) : Set V :=
  Nat.rec A (fun _ B => infectStep G r B) n

/-- The initial infected set A percolates if every vertex is infected eventually. -/
def Percolates (G : SimpleGraph V) (r : ℕ) (A : Set V) : Prop :=
  ∀ v : V, ∃ n : ℕ, v ∈ infectIter G r A n

/-- m(G, r), the smallest cardinality of a percolating set in G under the
r-neighbour bootstrap process.  The set of cardinalities of percolating sets is
nonempty, since the whole vertex set is infected from the start. -/
noncomputable def m (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Set V, A.ncard = k ∧ Percolates G r A}

theorem main :
    ∀ d : ℕ, 4 ≤ d → d ≠ 5 →
      m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
  sorry

end OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
