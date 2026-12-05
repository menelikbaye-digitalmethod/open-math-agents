import OMAStatements.S_opg_forcing_a_k_6_minor

namespace OMA.R_opg_forcing_a_k_6_minor_R1

open OMA.S_opg_forcing_a_k_6_minor

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, 7 ≤ G.degree v) → HasCompleteMinor G 6)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 7 → HasCompleteMinor G 6)

theorem main : H1 → H2 → type_of% @OMA.S_opg_forcing_a_k_6_minor.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_forcing_a_k_6_minor_R1
