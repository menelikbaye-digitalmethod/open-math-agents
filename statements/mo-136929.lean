import Mathlib

/-!
# Maximum automorphism group for a 3-connected cubic graph

Source: https://mathoverflow.net/questions/136929
Credit: @petepp2

Let `a(n)` be the greatest order of the automorphism group of a 3-connected cubic graph with `n`
vertices. The source conjectures that `a(n) < n · 2^{n/4}` for `n ≥ 16`. (The source notes that this
is known for vertex-transitive graphs; the general case is open.)

We state it for every graph, which is equivalent to the bound on the maximum `a(n)`: for `n ≥ 16`,
every simple graph on `n` vertices that is cubic (3-regular) and 3-connected has fewer than
`n · 2^{n/4}` automorphisms. The exponent `n/4` is real.

Mathlib has no vertex connectivity, so `ThreeConnected` uses the standard definition: at least four
vertices, and the graph stays connected after deleting any set of at most two vertices.
-/

namespace OMA.S_mo_136929

/-- A finite graph is 3-connected if it has at least 4 vertices and removing any set of at most
two vertices leaves a connected graph. -/
def ThreeConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

/-- MathOverflow 136929: for `n ≥ 16`, every 3-connected cubic graph on `n` vertices has
fewer than $n \cdot 2^{n/4}$ automorphisms. -/
theorem main : ∀ n : ℕ, 16 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G →
      (Nat.card (G ≃g G) : ℝ) < n * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  sorry

end OMA.S_mo_136929
