import OMAStatements.S_oeis_a324309

namespace OMA.R_oeis_a324309_R1

open OMA.S_oeis_a324309

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 126 < n → (2) ∈ {m : ℕ | ¬ 10 ∣ m ∧ HasDouble (m ^ n)}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 126 < n → ∀ m ∈ {m : ℕ | ¬ 10 ∣ m ∧ HasDouble (m ^ n)}, (2) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324309.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a324309_R1
