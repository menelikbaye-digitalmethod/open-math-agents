import OMAStatements.S_mo_388967

namespace OMA.R_mo_388967_R1

open OMA.S_mo_388967

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (2 * n - 1) ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}, (2 * n - 1) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_mo_388967.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_mo_388967_R1
