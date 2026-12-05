import OMAStatements.S_oeis_a387731

namespace OMA.R_oeis_a387731_R1

open OMA.S_oeis_a387731
open Classical

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n, 0 < n → 0 < a n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n m, 0 < n → 0 < m → a n = a m → n = m)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ m, 0 < m → ∃ n, 0 < n ∧ a n = m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387731.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a387731_R1
