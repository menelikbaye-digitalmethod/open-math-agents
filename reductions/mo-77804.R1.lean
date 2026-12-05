import OMAStatements.S_mo_77804

namespace OMA.R_mo_77804_R1

open OMA.S_mo_77804

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ N k : ℕ, k ≤ N → ((k * (N - k) + k * (k - 1) / 2)) ∈ {m : ℕ | ∃ E : Finset (Fin N × Fin N), IsAcyclic N E ∧ OutDegLe N k E ∧ E.card = m}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ N k : ℕ, k ≤ N → ∀ m ∈ {m : ℕ | ∃ E : Finset (Fin N × Fin N), IsAcyclic N E ∧ OutDegLe N k E ∧ E.card = m}, m ≤ ((k * (N - k) + k * (k - 1) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_77804.main := by
  intro h1 h2 N k hk
  exact ⟨h1 N k hk, fun m hm => h2 N k hk m hm⟩

end OMA.R_mo_77804_R1
