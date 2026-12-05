import OMAStatements.S_opg_small_universal_point_sets_for_planar_graphs

/-!
# Small universal point sets: a natural-constant core

The target asks for a real `C` with `n`-universal point sets of size at most `C n` for all large `n`. `H2` is the
natural-constant core: naturals `C, N` such that every `n ≥ N` has an `n`-universal point set with at most `C n`
points. `H1` is the bridge: cast the size bound to `ℝ` and turn `n ≥ N` into an eventual statement.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1

open Filter Asymptotics

/-- Bridge: naturals `C, N` with universal sets of size `≤ C n` for `n ≥ N` give the real statement. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n ≥ N, ∃ P : Finset (ℝ × ℝ), P.card ≤ C * n ∧
      OMA.S_opg_small_universal_point_sets_for_planar_graphs.IsUniversal n P) →
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∃ P : Finset (ℝ × ℝ), (P.card : ℝ) ≤ C * n ∧
      OMA.S_opg_small_universal_point_sets_for_planar_graphs.IsUniversal n P

/-- Core: naturals `C, N`, and for every `n ≥ N` an `n`-universal point set with at most `C n` points. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∃ P : Finset (ℝ × ℝ), P.card ≤ C * n ∧
      OMA.S_opg_small_universal_point_sets_for_planar_graphs.IsUniversal n P

theorem main : H1 → H2 → type_of% @OMA.S_opg_small_universal_point_sets_for_planar_graphs.main := fun h1 h2 => h1 h2

end OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1
