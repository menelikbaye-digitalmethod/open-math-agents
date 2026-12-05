import Mathlib

/-!
# Bounded longest path transversal number

Source: https://mathoverflow.net/questions/453558

Credit: @max-otc

The question asks whether there is a constant c such that every finite connected graph G has a set of at most c vertices meeting every longest path (that is, lpt(G) ≤ c).
Conventions: graphs are finite (Fintype vertex type) and simple. A path is a Walk with IsPath. A longest path is a path whose length is at least that of every path in G. lpt(G) ≤ c is stated as the existence of a vertex set S with card ≤ c meeting the support of every longest path.
The claim is stated in the direction 'such a constant exists', as the question is asked; the source gives no expectation.
-/

namespace OMA.S_mo_453558

/-- A path `p` in `G` is longest if it is a path and no path in `G` is longer. -/
def IsLongest {V : Type} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

theorem main : ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ S : Finset V, S.card ≤ c ∧
      ∀ (u v : V) (p : G.Walk u v), IsLongest G p → ∃ x ∈ S, x ∈ p.support := by
  sorry

end OMA.S_mo_453558
