import OMAStatements.S_opg_universal_steiner_triple_systems

namespace OMA.R_opg_universal_steiner_triple_systems_R1

open OMA.S_opg_universal_steiner_triple_systems

/-- There is a universal Steiner triple system of order `13`. -/
def H1 : Prop := 13 ∈ {n : ℕ | HasUniversalSystem n}

/-- Every universal Steiner triple system has order at least `13`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | HasUniversalSystem n}, 13 ≤ n

/-- Every Steiner triple system of order `13` is universal. -/
def H3 : Prop :=
  ∀ blocks : Finset (Finset (Fin 13)), IsSteinerTripleSystem blocks → IsUniversal blocks

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_universal_steiner_triple_systems.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_opg_universal_steiner_triple_systems_R1
