import OMAStatements.S_opg_odd_cycle_transversal_in_triangle_free_graphs

/-!
# Odd-cycle transversal: split off graphs on at most four vertices

H1 is the case `n ≤ 4`. A cycle has at least three and at most `n` vertices, so an odd cycle
on at most four vertices is a triangle, which a triangle-free graph does not contain; the empty
edge set already works.
H2 is the remaining case `n ≥ 5`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

/-- Graphs on at most four vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → Fintype.card V ≤ 4 →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- The remaining case: at least five vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 5 ≤ Fintype.card V →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h1 h2 V _ G hG
  by_cases h : Fintype.card V ≤ 4
  · exact h1 V G hG h
  · exact h2 V G hG (by omega)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2
