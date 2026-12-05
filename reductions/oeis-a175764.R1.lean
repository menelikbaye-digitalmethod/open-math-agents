import OMAStatements.S_oeis_a175764

namespace OMA.R_oeis_a175764_R1

open OMA.S_oeis_a175764

/-- The residue classes in the first family reach a target after exactly one step. -/
def H1 : Prop :=
  ∀ n : ℕ, 29 < n →
    (n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8 ∨
      n % 10 = 9) →
    IsLeast {t : ℕ | Target (f^[t] n)} 1

/-- The residue classes modulo `130` reach a target after exactly nine steps. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (n % 130 = 3 ∨ n % 130 = 23 ∨ n % 130 = 55 ∨ n % 130 = 75 ∨ n % 130 = 107 ∨
      n % 130 = 127) →
    IsLeast {t : ℕ | Target (f^[t] n)} 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175764.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a175764_R1
