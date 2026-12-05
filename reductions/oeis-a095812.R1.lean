import OMAStatements.S_oeis_a095812

namespace OMA.R_oeis_a095812_R1

open OMA.S_oeis_a095812

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ i : ℕ, i < vals.length → (vals.getD i 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = i + 1}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ i : ℕ, i < vals.length → ∀ m ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = i + 1}, m ≤ (vals.getD i 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095812.main := by
  intro h1 h2 i hi
  exact ⟨h1 i hi, fun m hm => h2 i hi m hm⟩

end OMA.R_oeis_a095812_R1
