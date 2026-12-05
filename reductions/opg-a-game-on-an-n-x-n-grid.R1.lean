import OMAStatements.S_opg_a_game_on_an_n_x_n_grid

namespace OMA.R_opg_a_game_on_an_n_x_n_grid_R1

open OMA.S_opg_a_game_on_an_n_x_n_grid

/-- The proposed least term has the first-player winning property. -/
def H1 : Prop := 5 ∈ {n : ℕ | 0 < n ∧ FirstForcesWin n true ∅ ∅}

/-- Every term with the first-player winning property is at least the proposed least term. -/
def H2 : Prop := ∀ x ∈ {n : ℕ | 0 < n ∧ FirstForcesWin n true ∅ ∅}, 5 ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_game_on_an_n_x_n_grid.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_a_game_on_an_n_x_n_grid_R1
