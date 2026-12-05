import OMAReductions.R_oeis_a070548_R1

namespace OMA.R_oeis_a070548_R1_H2_R1

open OMA.S_oeis_a070548

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Filter.Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n) Filter.atTop (nhds (3 / Real.pi ^ 2)))

theorem main : H1 → H2 → OMA.R_oeis_a070548_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a070548_R1_H2_R1
