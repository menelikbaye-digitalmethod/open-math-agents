import OMAStatements.S_oeis_a247938

namespace OMA.R_oeis_a247938_R1

open OMA.S_oeis_a247938

/-- The fifth ratio has the proposed maximal value. -/
def H1 : Prop := ratio 5 = 135 / 128

/-- Every ratio is bounded by `135/128`. -/
def H2 : Prop :=
  ∀ x ∈ {x : ℚ | ∃ n : ℕ, 1 ≤ n ∧ x = ratio n}, x ≤ 135 / 128

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247938.main := by
  intro h1 h2
  have hmem : (135 / 128 : ℚ) ∈ {x : ℚ | ∃ n : ℕ, 1 ≤ n ∧ x = ratio n} :=
    ⟨5, by norm_num, h1.symm⟩
  exact ⟨⟨hmem, h2⟩, h1⟩

end OMA.R_oeis_a247938_R1
