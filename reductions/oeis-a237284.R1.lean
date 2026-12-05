import OMAStatements.S_oeis_a237284

-- Reduction oeis-a237284.R1 of A237284: Number of ordered ways to write 2*n = p + q with p, q and A000720(p) all prime.
-- Credit: @stoyanov-x
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a237284_R1

open OMA.S_oeis_a237284

/-- Existence of a representation for every index above `2`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → 0 < a n

/-- Uniqueness outside the eleven exceptions listed in the OEIS entry. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → a n = 1 →
    n ∈ ({3, 6, 13, 16, 19, 28, 34, 40, 61, 166, 278} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237284.main := by
  intro hExistence hUniqueness
  exact ⟨hExistence, hUniqueness⟩

end OMA.R_oeis_a237284_R1
