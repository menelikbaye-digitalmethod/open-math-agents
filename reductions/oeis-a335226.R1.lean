import OMAStatements.S_oeis_a335226

namespace OMA.R_oeis_a335226_R1

open OMA.S_oeis_a335226

/-- The proposed greatest term has the strict doubling inequality. -/
def H1 : Prop := 22564 ∈ {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) < G (4 * m)}

/-- Every term with the strict doubling inequality is at most `22564`. -/
def H2 : Prop := ∀ n ∈ {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) < G (4 * m)}, n ≤ 22564

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335226.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335226_R1
