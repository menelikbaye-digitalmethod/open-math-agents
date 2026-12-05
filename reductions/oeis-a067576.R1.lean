import OMAStatements.S_oeis_a067576

namespace OMA.R_oeis_a067576_R1

open OMA.S_oeis_a067576

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ j : ℕ, ((max 1 j)) ∈ {r : ℕ | 0 < r ∧ ∀ i ≥ r, entry (i+1) (j+1)+1 = 2*(entry i (j+1)+1)}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ m ∈ {r : ℕ | 0 < r ∧ ∀ i ≥ r, entry (i+1) (j+1)+1 = 2*(entry i (j+1)+1)}, ((max 1 j)) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067576.main := by
  intro h1 h2 j
  exact ⟨h1 j, fun m hm => h2 j m hm⟩

end OMA.R_oeis_a067576_R1
