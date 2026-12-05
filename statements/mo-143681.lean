import Mathlib

/-!
# Graphs with many positive eigenvalues of their distance matrix

Source: https://mathoverflow.net/questions/143681 (Jernej Azarija, Oct 1 2013; also Question 1 in
arXiv:1303.4517 / Discrete Mathematics 315 (2014), 65-68).
Credit: @LewisCrabtree

For a simple connected graph `G`, let `D(G)` be its shortest-path distance matrix, and let
`n₊(G)` and `n₋(G)` denote the numbers of strictly positive and strictly negative eigenvalues
of `D(G)` (counted with multiplicity), respectively. A connected simple graph `G` is called
optimistic if `n₊(G) > n₋(G)`.

Computer verification established that no optimistic graph exists on at most 11 vertices, while
the Paley graph of order 13 is optimistic (and more generally every conference graph of order
strictly greater than 9 is optimistic). The source asks:

  Is there any optimistic graph of order 12? If not, is the Paley graph of order 13 the unique
  smallest optimistic graph?

Conventions:
- Simple finite graphs on `n` vertices are modelled as `SimpleGraph (Fin n)`.
- `distMatrix G` is the real symmetric matrix with `(u, v)` entry `(G.dist u v : ℝ)`, where
  `SimpleGraph.dist` is the shortest-path graph distance.
- Since `distMatrix G` is real symmetric (`IsHermitian`), its eigenvalues counted with
  multiplicity are given by Mathlib's `Matrix.IsHermitian.eigenvalues`.
- `paley13` is the Paley graph on `ZMod 13`, where distinct `u, v` are adjacent iff `u - v`
  is a square in `ZMod 13`.
- `main` states the two-part conjectured affirmative characterization that the Paley graph of
  order 13 is the unique smallest optimistic graph: no optimistic graph exists on 12 vertices,
  and every optimistic graph on 13 vertices is isomorphic to `paley13`.
-/

namespace OMA.S_mo_143681

/-- The distance matrix `D(G)` of a graph on `Fin n`, with entry `(u, v)` equal to the
shortest-path distance `G.dist u v` viewed as a real number. -/
noncomputable def distMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => (G.dist u v : ℝ)

/-- The eigenvalues (with multiplicity) of the real symmetric distance matrix `distMatrix G`. -/
noncomputable def distEigenvalues {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → ℝ :=
  (show (distMatrix G).IsHermitian by
    ext i j
    simp [distMatrix, SimpleGraph.dist_comm]).eigenvalues

/-- The number `n₊(G)` of strictly positive eigenvalues of `D(G)`, counted with multiplicity. -/
noncomputable def numPos {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => 0 < distEigenvalues G i).card

/-- The number `n₋(G)` of strictly negative eigenvalues of `D(G)`, counted with multiplicity. -/
noncomputable def numNeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => distEigenvalues G i < 0).card

/-- A connected simple graph `G` is optimistic if its distance matrix has strictly more
positive eigenvalues than negative eigenvalues: `n₊(G) > n₋(G)`. -/
def IsOptimistic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ numNeg G < numPos G

/-- The Paley graph of order 13: vertices are `ZMod 13`, with distinct vertices `u, v`
adjacent iff `u - v` is a square in `ZMod 13`. -/
def paley13 : SimpleGraph (ZMod 13) where
  Adj u v := u ≠ v ∧ IsSquare (u - v)
  symm := ⟨fun u v ⟨hne, a, ha⟩ => by
    refine ⟨hne.symm, 5 * a, ?_⟩
    have h25 : (5 : ZMod 13) * 5 = -1 := by decide
    calc v - u = -(u - v) := by ring
      _ = (-1) * (a * a) := by rw [ha]; ring
      _ = (5 * 5) * (a * a) := by rw [← h25]
      _ = (5 * a) * (5 * a) := by ring⟩
  loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩

/-- No optimistic graph has order 12, and the Paley graph of order 13 is the unique
optimistic graph of order 13 up to isomorphism. -/
theorem main :
    (∀ G : SimpleGraph (Fin 12), ¬ IsOptimistic G) ∧
    (∀ G : SimpleGraph (Fin 13), IsOptimistic G → Nonempty (G ≃g paley13)) := by
  sorry

end OMA.S_mo_143681
