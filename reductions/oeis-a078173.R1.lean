import OMAStatements.S_oeis_a078173

namespace OMA.R_oeis_a078173_R1

open OMA.S_oeis_a078173

/-- The largest possible first parameter in a solution is `n * (n + 2)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsGreatest {t : ℕ | ∃ r s : ℕ, Sol n r s t} (n * (n + 2))

/-- The largest possible second parameter in a solution is `2 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsGreatest {s : ℕ | ∃ r t : ℕ, Sol n r s t} (2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078173.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a078173_R1
