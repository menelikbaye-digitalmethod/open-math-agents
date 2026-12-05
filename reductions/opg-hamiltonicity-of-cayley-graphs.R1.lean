import OMAStatements.S_opg_hamiltonicity_of_cayley_graphs

/-!
# Hamiltonicity of Cayley graphs: split off groups of prime order

H1 is the case where `|G|` is prime. A generating set `S` of a group with at least three
elements contains some `s ≠ 1`; in a group of prime order `s` generates `G`, so right
multiplication by `s` is a single cycle through all of `G`, and each step `g ↦ g s` is an edge of
the Cayley graph. That cycle is Hamiltonian.
H2 is the remaining case: `|G|` is not prime.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1

open OMA.S_opg_hamiltonicity_of_cayley_graphs

/-- Groups of prime order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    (Fintype.card G).Prime →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

/-- The remaining case: `|G|` is not prime. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_opg_hamiltonicity_of_cayley_graphs.main := by
  intro h1 h2 G _ _ _ h3
  by_cases hp : (Fintype.card G).Prime
  · exact h1 G h3 hp
  · exact h2 G h3 hp

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1
