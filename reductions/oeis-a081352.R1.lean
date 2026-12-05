import OMAStatements.S_oeis_a081352

namespace OMA.R_oeis_a081352_R1

open OMA.S_oeis_a081352

/-- Preservation is equivalent to being at least the threshold. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)

/-- The threshold is the least positive preserving value. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n)

/-- The threshold has the displayed closed form. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a081352.main := by
  intro h1 h2 h3 n hn
  exact ⟨h1 n hn, h2 n hn, h3 n hn⟩

end OMA.R_oeis_a081352_R1
