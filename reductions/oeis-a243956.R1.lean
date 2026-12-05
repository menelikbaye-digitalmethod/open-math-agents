import OMAStatements.S_oeis_a243956

-- Reduction oeis-a243956.R1 of OEIS A243956: sums of two members of A002822
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a243956: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1701`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1701`. This is the open conjecture.
-/

namespace OMA.R_oeis_a243956_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 701 < n → n ≤ 1701 →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 701 < n → 1701 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243956.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 1701
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a243956_R1
