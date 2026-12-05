import OMAStatements.S_wp_fatou_conjecture

namespace OMA.R_wp_fatou_conjecture_R1

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (IsOpen {c : ℂ | IsHyperbolicParam c})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Dense {c : ℂ | IsHyperbolicParam c})

theorem main : H1 → H2 → type_of% @OMA.S_wp_fatou_conjecture.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_fatou_conjecture_R1
