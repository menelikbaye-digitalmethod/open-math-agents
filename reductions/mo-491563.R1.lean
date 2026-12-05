import OMAStatements.S_mo_491563

namespace OMA.R_mo_491563_R1

open OMA.S_mo_491563
open scoped BigOperators

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n b e : ℕ, 1 < n → 1 < e → centralTrinomial n ≠ b ^ e)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (qLogConvexTail (weightedTrinomial 2))

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (qLogConvexTail (weightedTrinomial 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491563.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_491563_R1
