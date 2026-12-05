import Mathlib

/-!
# Return probabilities on transient transitive graphs are O(ρ^n n^(-3/2))

Source: https://arxiv.org/abs/2106.03174
Credit: Sudharsan Rajendiran

For simple random walk (X_n) on a transitive graph with spectral radius ρ, let
u_n = P[X_n = X_0] be the n-step return probability. The abstract of arXiv:2106.03174 recalls
the folklore conjecture that on transient, transitive graphs u_n / ρ^n is at most of the order
n^(-3/2), and proves it for graphs with a closed, transitive, amenable and nonunimodular subgroup
of automorphisms. This file states the folklore conjecture in general.

Conventions. G is a simple graph on a type V, connected, locally finite (every neighbour set is
finite) and vertex-transitive (graph automorphisms act transitively on V); hence it is d-regular
for some d, and the n-step return probability of simple random walk at v is
u_n = (number of closed walks of length n at v) / d^n. The spectral radius is
ρ = limsup u_n^(1/n). Transience of simple random walk means that the sum of the u_n is finite.
At most of the order n^(-3/2) is read as u_n = O(ρ^n n^(-3/2)) as n → ∞.
-/

namespace OMA.S_arxiv_2106_03174

/-- The n-step return probability at v of simple random walk on G (for a regular graph):
the number of closed walks of length n at v divided by deg(v)^n. -/
noncomputable def retProb {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) : ℝ :=
  ({p : G.Walk v v | p.length = n}.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) ^ n

/-- The spectral radius ρ = limsup u_n^(1/n). -/
noncomputable def specRad {V : Type} (G : SimpleGraph V) (v : V) : ℝ :=
  Filter.limsup (fun n : ℕ => retProb G v n ^ ((1 : ℝ) / n)) Filter.atTop

/-- Folklore conjecture: on a transient, transitive (connected, locally finite) graph,
u_n = O(ρ^n n^(-3/2)). -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
      (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      ∀ v : V, Summable (retProb G v) →
        Asymptotics.IsBigO Filter.atTop (retProb G v)
          (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  sorry

end OMA.S_arxiv_2106_03174
