import OMAStatements.S_opg_oriented_trees_in_n_chromatic_digraphs

/-!
# Burr's conjecture: split off directed paths

H1 is the case where the oriented tree `T` is a directed path, i.e. some ordering of its
vertices sends every arc `a → b` to consecutive positions `σ b = σ a + 1`. This case holds by the
Gallai–Roy theorem: a digraph whose underlying graph has chromatic number at least `k` contains a
directed path on `k` vertices (and `2k - 2 ≥ k` for `k ≥ 2`).
H2 is the remaining case: `T` is not a directed path.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

/-- `T` is a directed path. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      ContainsSubdigraph D T

/-- The remaining case: `T` is not a directed path. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  intro h1 h2 k hk V _ D hχ T hT
  by_cases h : ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1
  · exact h1 k hk V D hχ T hT h
  · exact h2 k hk V D hχ T hT h

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1
