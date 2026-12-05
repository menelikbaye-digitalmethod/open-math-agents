import OMAStatements.S_mse_3271457

namespace OMA.R_mse_3271457_R1

open OMA.S_mse_3271457
open scoped BigOperators

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ((primePowerSum n).Prime ↔ n = 2 ∨ n = 4 ∨ n = 24))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n →
        ((alternatingPrimePowerSum n).toNat.Prime ↔ n = 2 ∨ n = 4))

theorem main : H1 → H2 → type_of% @OMA.S_mse_3271457.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mse_3271457_R1
