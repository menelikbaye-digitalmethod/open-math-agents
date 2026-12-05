import OMAReductions.R_mo_332147_R1

namespace OMA.R_mo_332147_R1_H2_R1


/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 6 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (-(n : ℤ)) p = -1)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → ¬IsSquare (2*n) → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1)

theorem main : H1 → H2 → OMA.R_mo_332147_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_332147_R1_H2_R1
