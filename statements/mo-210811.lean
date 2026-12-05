import Mathlib

/-!
# Minimally `ε`-tough graphs have a vertex of degree `1`?

Source: https://mathoverflow.net/questions/210811
Credit: @petepp2

A graph is `t`-tough if deleting any vertex set `S` that disconnects it leaves at most `|S|/t`
components; it is minimally `t`-tough if it is `t`-tough but deleting any edge makes it not
`t`-tough. Kriesell conjectured that every minimally `1`-tough graph has a vertex of degree `2`. The
question: is there `ε > 0` such that every minimally `ε`-tough graph has a vertex of degree `1`?

We state the positive answer for finite graphs with at least two vertices (a single vertex has no
edges and is vacuously minimally tough). Components are counted in the subgraph induced on the
complement of `S`.
-/

namespace OMA.S_mo_210811

/-- The number of connected components after deleting the vertex set `S`. -/
noncomputable def comps {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent

/-- `G` is `t`-tough. -/
def Tough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ comps G S → t * comps G S ≤ S.card

/-- `G` is minimally `t`-tough. -/
def MinTough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) : Prop :=
  Tough G t ∧ ∀ e ∈ G.edgeSet, ¬ Tough (G.deleteEdges {e}) t

/-- MathOverflow 210811: for some `ε > 0`, every minimally `ε`-tough graph on at least two vertices
has a vertex of degree `1`. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], MinTough G ε → ∃ v, G.degree v = 1 := by
  sorry

end OMA.S_mo_210811
