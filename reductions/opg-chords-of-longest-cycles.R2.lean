import OMAStatements.S_opg_chords_of_longest_cycles

/-!
# Chords of longest cycles: split off Hamiltonian graphs

H1 is the case of Hamiltonian 3-connected graphs. A longest cycle then has length `n` and passes
through every vertex. Every vertex has degree at least `3` (fewer neighbours would form a cut
of size below `3`), so `G` has at least `3n/2 > n` edges, and some edge outside the cycle joins
two cycle vertices: a chord.
H2 is the remaining case: non-Hamiltonian 3-connected graphs.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_chords_of_longest_cycles_R2

open OMA.S_opg_chords_of_longest_cycles

/-- Hamiltonian 3-connected graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    G.IsHamiltonian → ∀ (u : V) (c : G.Walk u u), IsLongestCycle c → HasChord c

/-- Non-Hamiltonian 3-connected graphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ¬ G.IsHamiltonian → ∀ (u : V) (c : G.Walk u u), IsLongestCycle c → HasChord c

theorem main : H1 → H2 → type_of% @OMA.S_opg_chords_of_longest_cycles.main := by
  intro h1 h2 V _ G hk
  classical
  by_cases hH : G.IsHamiltonian
  · exact h1 V G hk hH
  · exact h2 V G hk hH

end OMA.R_opg_chords_of_longest_cycles_R2
