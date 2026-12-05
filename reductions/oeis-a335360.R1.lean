import OMAStatements.S_oeis_a335360

namespace OMA.R_oeis_a335360_R1

open OMA.S_oeis_a335360

/-- The proposed greatest term has the strict quadrupling inequality. -/
def H1 : Prop := 353 ∈ {m : ℕ | 1 ≤ m ∧ G (4 * m) < G (2 * m)}

/-- Every term with the strict quadrupling inequality is at most `353`. -/
def H2 : Prop := ∀ n ∈ {m : ℕ | 1 ≤ m ∧ G (4 * m) < G (2 * m)}, n ≤ 353

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335360.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335360_R1
