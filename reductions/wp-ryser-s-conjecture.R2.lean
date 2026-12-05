import OMAStatements.S_wp_ryser_s_conjecture

/-!
# Ryser's conjecture: split off hypergraphs with at most `r - 1` edges

H1 is the case `|H| ≤ r - 1`. If `H` is empty, take `T = M = ∅`. Otherwise one edge is a matching
`M` of size `1`, and the vertices of the edges in part `0` (one per edge) form a cover `T` with
`|T| ≤ |H| ≤ (r - 1) · 1`.
H2 is the remaining case `|H| ≥ r`.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_ryser_s_conjecture_R2

/-- At most `r - 1` edges. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), H.card ≤ r - 1 →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

/-- The remaining case: at least `r` edges. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)), r ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → type_of% @OMA.S_wp_ryser_s_conjecture.main := by
  intro h1 h2 r hr V _ _ part H hH
  by_cases h : H.card ≤ r - 1
  · exact h1 r hr V part H h hH
  · exact h2 r hr V part H (by omega) hH

end OMA.R_wp_ryser_s_conjecture_R2
