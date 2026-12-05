import OMAStatements.S_opg_coloring_the_union_of_degenerate_graphs

/-!
# Colouring the union of degenerate graphs: split off linear forests

H1 is the case where the forest `G₁` has maximum degree at most `2` (a linear forest). Then
`G₁ ⊔ G₂` is `4`-degenerate: in any nonempty vertex set pick a vertex with at most `2`
`G₂`-neighbours there; it has at most `2` `G₁`-neighbours in total. A `4`-degenerate graph is
greedily `5`-colourable.
H2 is the remaining case: `G₁` has a vertex of degree at least `3`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2

open OMA.S_opg_coloring_the_union_of_degenerate_graphs

/-- `G₁` has maximum degree at most `2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →
    (∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2) →
    (G₁ ⊔ G₂).Colorable 5

/-- The remaining case: `G₁` has a vertex of degree at least `3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →
    (∃ v, 3 ≤ (Finset.univ.filter (fun w => G₁.Adj v w)).card) →
    (G₁ ⊔ G₂).Colorable 5

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_the_union_of_degenerate_graphs.main := by
  intro h1 h2 V _ _ G₁ G₂ _ _ hd1 hd2
  by_cases h : ∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2
  · exact h1 V G₁ G₂ hd1 hd2 h
  · push_neg at h
    obtain ⟨v, hv⟩ := h
    exact h2 V G₁ G₂ hd1 hd2 ⟨v, hv⟩

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2
