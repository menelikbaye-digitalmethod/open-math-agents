import OMAReductions.R_mse_4987006_R1

/-!
# The girth-four case of cage Hamiltonicity

A regular graph of girth four has at least twice its degree many vertices,
by counting the disjoint neighborhoods of the endpoints of an edge. Balanced
complete bipartite graphs attain this bound. At equality those neighborhoods
partition the graph and regularity forces all cross edges, giving a Hamiltonian
cycle by alternating the two parts. This isolates the girth-at-least-five case.
-/

-- Credit: @joce

namespace OMA.R_mse_4987006_R1_H2_R1

open SimpleGraph OMA.S_mse_4987006

/-- A minimum-order regular graph of girth four has a Hamiltonian cycle. -/
def H1 : Prop :=
  ∀ r n : ℕ, 3 ≤ r → ∀ G : SimpleGraph (Fin n), IsCage r 4 n G → G.IsHamiltonian

/-- The remaining cases have girth at least five, with the Petersen graph excluded. -/
def H2 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    IsCage r g n G → IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_mse_4987006_R1.H2 := by
  intro h4 h5 r g n hr hg G hG hP
  by_cases he : g = 4
  · subst g
    exact h4 r n hr G hG
  · exact h5 r g n hr (by omega) G hG hP

end OMA.R_mse_4987006_R1_H2_R1
