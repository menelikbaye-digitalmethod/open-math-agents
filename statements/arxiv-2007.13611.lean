import Mathlib

/-!
# Non-backtracking Spectrum: Unitary Eigenvalues and Diagonalizability

Source: https://arxiv.org/abs/2007.13611
Credit: @marcusbuffett

Row text (Torres, Non-backtracking Spectrum: Unitary Eigenvalues and Diagonalizability):
We formulate a conjecture on necessary and sufficient conditions for the diagonalizability of the
non backtracking matrix.

The conjecture of Section 4.3 of the source reads: the NB-matrix of $G$ is diagonalizable if and only
if $G$ has empty $1$-shell.

Reading choices:
* As in Section 2 of the source, graphs are finite, simple, undirected, connected and have at least
  two nodes. Vertices are `Fin n`.
* The non-backtracking matrix is indexed by the directed edges (arcs) `u → v` of `G`, with entry
  `1` in row `u → v` and column `x → y` when `v = x` and `y ≠ u`, and `0` otherwise.
* Diagonalizable means diagonalizable over `ℂ`: `B = P * diagonal d * P⁻¹` for an invertible `P`.
* The `2`-core of `G` is the maximal induced subgraph of minimum degree at least `2`, and the
  `1`-shell is the set of nodes outside the `2`-core. A node lies in the `2`-core exactly when it
  lies in some vertex set `S` in which every node has at least two neighbours inside `S` (the
  union of all such sets is the `2`-core), so `EmptyOneShell G` says every node lies in such a set.
-/

namespace OMA.S_arxiv_2007_13611

/-- The directed edges (arcs) of `G`. -/
abbrev Arc {n : ℕ} (G : SimpleGraph (Fin n)) := {p : Fin n × Fin n // G.Adj p.1 p.2}

/-- The non-backtracking matrix of `G` over `ℂ`. -/
noncomputable def nbMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Arc G) (Arc G) ℂ :=
  fun a b => if a.1.2 = b.1.1 ∧ b.1.2 ≠ a.1.1 then 1 else 0

/-- A square complex matrix is diagonalizable. -/
def IsDiagonalizable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  ∃ P : Matrix ι ι ℂ, ∃ d : ι → ℂ, IsUnit P ∧ M = P * Matrix.diagonal d * P⁻¹

/-- Every node of `G` lies in the `2`-core, i.e. the `1`-shell of `G` is empty. -/
def EmptyOneShell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v : Fin n, ∃ S : Finset (Fin n), v ∈ S ∧ ∀ x ∈ S, 2 ≤ (S.filter (G.Adj x)).card

/-- Torres's conjecture: for a connected simple graph on at least two nodes, the non-backtracking
matrix is diagonalizable if and only if the `1`-shell is empty. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected →
      (IsDiagonalizable (nbMatrix G) ↔ EmptyOneShell G) := by
  sorry

end OMA.S_arxiv_2007_13611
