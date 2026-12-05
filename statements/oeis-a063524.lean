import Mathlib

/-!
# A063524: Characteristic function of 1.

Source: https://oeis.org/A063524
Credit: @Squee451

Data (offset 0): 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, ...

Conjecture (Christopher Hunt Gribble, Jul 11 2013, in the entry's comments): a(n) for
1 <= n <= 4 and conjectured for n > 4 is the number of Hamiltonian circuits in a 2n X 2n square
lattice of nodes, reduced for symmetry, where the orbits under the symmetry group of the square,
D4, have 1 element. (When n=1, there is only 1 Hamiltonian circuit in a 2 X 2 square lattice; the
circuit is the same when rotated and/or reflected and so has only 1 orbital element.)

So the claim is: for every n >= 1, the number of Hamiltonian circuits of the 2n X 2n lattice that
are mapped to themselves by every symmetry of the square is 1 if n = 1 and 0 otherwise.

Conventions.
* The nodes are the pairs `(i, j)` with `0 ≤ i, j < 2n`; two nodes are joined in the lattice when
  they differ by 1 in exactly one coordinate.
* A Hamiltonian circuit, as an undirected set of edges with no starting point, is a subgraph `G`
  of the lattice on all the nodes that is connected and in which every node has exactly two
  neighbours (a finite connected graph with all degrees 2 is a single cycle through all nodes).
* The orbit of a circuit under D4 has one element when the circuit is invariant under the
  quarter turn `(i, j) ↦ (j, 2n-1-i)` and the diagonal reflection `(i, j) ↦ (j, i)`, which
  generate D4. Circuits with a one-element orbit are counted once each when reducing for symmetry.
-/

namespace OMA.S_oeis_a063524

/-- The nodes of the `2n × 2n` lattice. -/
abbrev Node (n : ℕ) := Fin (2 * n) × Fin (2 * n)

/-- The lattice graph: nodes at distance 1 in exactly one coordinate. -/
def lattice (n : ℕ) : SimpleGraph (Node n) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => by omega) (fun h => by omega)⟩

/-- Quarter turn of the square. -/
def rot {n : ℕ} (v : Node n) : Node n := (v.2, v.1.rev)

/-- Reflection in the main diagonal. -/
def diag {n : ℕ} (v : Node n) : Node n := (v.2, v.1)

/-- `G` is a Hamiltonian circuit of the lattice. -/
def IsHamiltonianCircuit {n : ℕ} (G : SimpleGraph (Node n)) : Prop :=
  G ≤ lattice n ∧ G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2

/-- `G` is mapped to itself by every symmetry of the square. -/
def IsD4Invariant {n : ℕ} (G : SimpleGraph (Node n)) : Prop :=
  ∀ u v, (G.Adj (rot u) (rot v) ↔ G.Adj u v) ∧ (G.Adj (diag u) (diag v) ↔ G.Adj u v)

theorem main : ∀ n : ℕ, 1 ≤ n →
    {G : SimpleGraph (Node n) | IsHamiltonianCircuit G ∧ IsD4Invariant G}.ncard =
      if n = 1 then 1 else 0 := by
  sorry

end OMA.S_oeis_a063524
