import OMAStatements.S_mo_442655

namespace OMA.R_mo_442655_R1

open OMA.S_mo_442655

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (if Even n then Real.sqrt 2 else 2) ∈ radii n

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m ∈ radii n, (if Even n then Real.sqrt 2 else 2) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_mo_442655.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_mo_442655_R1
