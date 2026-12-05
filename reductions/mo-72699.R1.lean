import OMAStatements.S_mo_72699

namespace OMA.R_mo_72699_R1

open OMA.S_mo_72699

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}, m ≤ (f n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_72699.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_mo_72699_R1
