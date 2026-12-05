import Mathlib

/-!
# OEIS A006428: loopless isthmus-free tree-rooted planar maps with 3 vertices

Source: https://oeis.org/A006428
`a(n)` is the number of loopless tree-rooted planar maps with 3 vertices and `n` faces and no
isthmuses (offset 1, terms 0, 3, 36, 135, 360, 798, 1568, ...).
Conjecture (Sean A. Irvine, Apr 10 2017), for `n > 1`: `a(n) = n*(n+1)*(n^3+6*n^2+11*n-42) / 24`.
The entry adds (Andrew Howroyd, Apr 03 2021) that the above conjectures are true, so this is a
solved problem; it is recorded here as stated in the entry.

Conventions. Maps are combinatorial maps. A map with `E` edges lives on the darts `Fin (2E)`: a
pair of permutations `(σ, α)` with `α` a fixed-point-free involution, whose cycles are the edges,
and `σ` the rotation at the vertices, whose cycles are the vertices; the faces are the cycles of
`σ * α` (other orientation conventions give the same number of faces), and the map is connected.
A connected map with `V` vertices, `E` edges and `F` faces is planar iff `V - E + F = 2`, so a
planar map with 3 vertices and `n` faces has `n + 1` edges: the darts are `Fin (2 (n + 1))`, and
`σ` has 3 cycles and `σ * α` has `n` cycles (fixed points count as cycles). For a set `S` of darts,
`dartGraph σ α S` joins `d` to `σ d`, and `d` to `α d` when `d ∈ S`; it is connected iff the
multigraph on the vertices with the edges in `S` is connected. A loop is an edge whose two darts
are at the same vertex; an isthmus is an edge whose removal disconnects the map; a spanning tree is
a set of `V - 1 = 2` edges (an `α`-closed set of 4 darts) that connects all the vertices. A
tree-rooted map is a rooted map with a distinguished spanning tree (Mullin). The root is the dart
`0`, and two such structures are the same tree-rooted map when a relabeling of the darts fixing `0`
carries the permutations and the tree of one to those of the other; `a n` is the number of these
classes. A brute-force count with these definitions gives `a(1), ..., a(4) = 0, 3, 36, 135`. The
formula is stated in `ℚ`, for `n ≥ 2`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a006428

/-- The graph on the darts joining `d` to `σ d`, and `d` to `α d` when `d ∈ S`. -/
def dartGraph {m : ℕ} (σ α : Equiv.Perm (Fin m)) (S : Set (Fin m)) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun d d' => d' = σ d ∨ (d ∈ S ∧ d' = α d)

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def numCycles {m : ℕ} (p : Equiv.Perm (Fin m)) : ℕ :=
  Nat.card (Quot p.SameCycle)

/-- `(σ, α, T)` is a loopless planar map with 3 vertices, `n` faces and no isthmus, on the darts
`Fin (2 (n + 1))`, together with a spanning tree `T` (given by its darts). -/
def IsTreeRootedMap (n : ℕ) (σ α : Equiv.Perm (Fin (2 * (n + 1)))) (T : Finset (Fin (2 * (n + 1)))) :
    Prop :=
  (∀ d, α (α d) = d ∧ α d ≠ d) ∧
    (dartGraph σ α Set.univ).Connected ∧
    numCycles σ = 3 ∧ numCycles (σ * α) = n ∧
    (∀ d, ¬ σ.SameCycle d (α d)) ∧
    (∀ d, (dartGraph σ α {x | x ≠ d ∧ x ≠ α d}).Connected) ∧
    (∀ d ∈ T, α d ∈ T) ∧ T.card = 4 ∧ (dartGraph σ α (T : Set (Fin (2 * (n + 1))))).Connected

/-- The structures on the darts `Fin (2 (n + 1))`: a permutation `σ`, an involution `α` and a tree. -/
abbrev Structure (n : ℕ) : Type :=
  Equiv.Perm (Fin (2 * (n + 1))) × Equiv.Perm (Fin (2 * (n + 1))) × Finset (Fin (2 * (n + 1)))

/-- A relabeling of the darts fixing the root dart `0` carries one structure to the other. -/
def RootedIso (n : ℕ) (x y : Structure n) : Prop :=
  ∃ π : Equiv.Perm (Fin (2 * (n + 1))), π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    (∀ d, y.1 (π d) = π (x.1 d) ∧ y.2.1 (π d) = π (x.2.1 d)) ∧ y.2.2 = x.2.2.image π

/-- A006428: the number of loopless tree-rooted planar maps with 3 vertices, `n` faces and no
isthmuses. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card (Quot fun x y : {x : Structure n // IsTreeRootedMap n x.1 x.2.1 x.2.2} =>
    RootedIso n x.1 y.1)

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 42) / 24 := by
  sorry

end OMA.S_oeis_a006428
