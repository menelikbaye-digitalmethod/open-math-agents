import Mathlib

/-!
# The Laplacian gap after removing a Hamiltonian cycle

Source: https://mathoverflow.net/questions/134280 (Felix Goldberg, CC BY-SA 4.0)

The Laplacian index is written in its Rayleigh variational form, evaluated
on unit vectors orthogonal to the constants. For a graph with at least two
vertices this gives the largest eigenvalue, including for the empty graph.
The positive bound depends only on the order. We allow the removed spanning
subgraph to be any connected spanning subgraph, which includes a Hamiltonian cycle.
-/

namespace OMA.S_mo_134280

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def CenteredUnit (n : ℕ) : Set (Vec n) := {x | ‖x‖ = 1 ∧ ∑ i, x i = 0}

open scoped Classical in
noncomputable def Energy {n : ℕ} (G : SimpleGraph (Fin n)) (x : Vec n) : ℝ :=
  (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2

noncomputable def LaplacianIndex {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (Energy G '' CenteredUnit n)

theorem main : ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ G C : SimpleGraph (Fin n), C ≤ G → C.Connected →
      ε ≤ LaplacianIndex G - LaplacianIndex (G \ C) := by
  sorry

end OMA.S_mo_134280
