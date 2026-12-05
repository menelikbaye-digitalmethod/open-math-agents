import OMAStatements.S_oeis_a401268

namespace OMA.R_oeis_a401268_R1

open OMA.S_oeis_a401268

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p, LesserTwin p → 3 < p → 3 * ((p + 1) / 3) = p + 1 ∧ p = 3 * ((p + 1) / 3) - 1 ∧ 3 * ((7 * p + 4) / 3) = 7 * p + 4 ∧ (7 * p + 4) / 3 = (p + 1) / 3 + 3 * ((p + 1) / 3) + (3 * ((p + 1) / 3) - 1) ∧ (7 * p + 4) / 3 = 7 * ((p + 1) / 3) - 1 ∧ (7 * p + 4) / 3 = (p + 1) / 3 + (p + 1) + p)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p, LesserTwin p → 3 < p → LesserTwin ((7 * p + 4) / 3) → IsLeast {q | LesserTwin q ∧ (7 * p + 4) / 3 ≤ q} ((7 * p + 4) / 3))

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ p q, LesserTwin p → 3 < p → IsLeast {q | LesserTwin q ∧ (7 * p + 4) / 3 ≤ q} q → Even (q - (7 * p + 4) / 3))

/-- Component 4 of the original conjunction. -/
def H4 : Prop :=
  ((∀ p, LesserTwin p → 3 < p → ∃ q, LesserTwin q ∧ (7 * p + 4) / 3 ≤ q) ↔ {p | LesserTwin p}.Infinite)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a401268.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a401268_R1
