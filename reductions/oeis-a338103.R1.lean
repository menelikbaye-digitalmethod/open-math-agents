import OMAStatements.S_oeis_a338103

namespace OMA.R_oeis_a338103_R1

open OMA.S_oeis_a338103

/-- The proposed greatest term has the exceptional sum-of-squares property. -/
def H1 : Prop := 4627 ∈ {n : ℕ | 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ ∃ x y z w k : ℕ, 1 ≤ k ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y + 3 * z = 4 ^ k}

/-- Every term with the exceptional sum-of-squares property is at most `4627`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ ∃ x y z w k : ℕ, 1 ≤ k ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y + 3 * z = 4 ^ k}, n ≤ 4627

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338103.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338103_R1
