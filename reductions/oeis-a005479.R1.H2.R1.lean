import OMAReductions.R_oeis_a005479_R1

namespace OMA.R_oeis_a005479_R1_H2_R1

open OMA.S_oeis_a005479

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ({p : ℕ | (∃ k : ℕ, lucas k = p) ∧ p.Prime ∧ p % 10 = 7} ⊆ ({7, 47, 2207} : Set ℕ))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ ¬ k.Prime ∧ lucas k = p ∧ p.Prime} ⊆ ({7, 47, 2207} : Set ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a005479_R1_H2_R1
