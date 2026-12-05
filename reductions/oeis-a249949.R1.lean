import OMAStatements.S_oeis_a249949

-- Reduction oeis-a249949.R1 of A249949: Number of generations between each single 1 in the Kolakoski sequence A000002 and its nearest double 1 ancestor.
-- Credit: @stoyanov-x
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a249949_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
          (fun n => OMA.S_oeis_a249949.a n = k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 / (3 : ℝ) ^ k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249949.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a249949_R1
