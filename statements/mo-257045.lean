import Mathlib

/-!
# Is the Petersen graph the only non-Hamiltonian cage?

Source: https://mathoverflow.net/questions/257045
Credit: @jarrettbranch

A `(ν, g)`-cage is a `ν`-regular graph of girth `g` with the least possible number of vertices.
The question asks (besides a question on cycle lengths): *is the Petersen graph the only
non-hamiltonian cage graph?* (The Petersen graph is the `(3, 5)`-cage.)

Conventions:
* Graphs are simple graphs on `Fin n`; girth is `SimpleGraph.girth` (the length of a shortest cycle;
  cages have cycles, so this is the usual girth). `G` is a `(ν, g)`-cage if it is `ν`-regular with
  girth `g`, and no graph on fewer vertices is `ν`-regular with girth `g`.
* The Petersen graph is the Kneser graph on the `2`-subsets of `Fin 5` (adjacent when disjoint).
* Cages are considered for `ν ≥ 3`, `g ≥ 3` (smaller degrees give cycles and single edges).
  `main` states the affirmative answer: every cage is Hamiltonian or isomorphic to the Petersen
  graph.
-/

namespace OMA.S_mo_257045

/-- The Petersen graph, as the Kneser graph `K(5, 2)`. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- `G` is a `ν`-regular graph on `Fin n` of girth `g`. -/
def IsRegGirth (ν g n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree ν ∧ G.girth = g

/-- `G` is a `(ν, g)`-cage. -/
def IsCage (ν g n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  IsRegGirth ν g n G ∧ ∀ m < n, ∀ H : SimpleGraph (Fin m), ¬ IsRegGirth ν g m H

/-- The question of mo-257045, in the affirmative. -/
theorem main : ∀ ν g n : ℕ, 3 ≤ ν → 3 ≤ g → ∀ G : SimpleGraph (Fin n), IsCage ν g n G →
    G.IsHamiltonian ∨ Nonempty (G ≃g petersen) := by
  sorry

end OMA.S_mo_257045
