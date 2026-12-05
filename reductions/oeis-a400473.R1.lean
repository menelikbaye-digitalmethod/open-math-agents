import OMAStatements.S_oeis_a400473

namespace OMA.R_oeis_a400473_R1

open OMA.S_oeis_a400473

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, Qualifies (primorial n) d ∧ d < primeAt n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) /
        (∑ n ∈ Finset.Icc 1 N, (primeAt n : ℝ))) Filter.atTop (nhds 0))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400473.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a400473_R1
