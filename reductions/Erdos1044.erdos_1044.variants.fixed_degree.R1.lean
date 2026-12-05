import FormalConjectures.ErdosProblems.«1044»

-- Reduction Erdos1044.erdos_1044.variants.fixed_degree.R1 of Erdős Problem 1044 — fixed degree
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target says that, with the degree `n` fixed, the least possible value of
-- `maxBoundaryLength` over admissible polynomials of degree `n` is attained by `X ^ n - 1`.
-- `IsLeast` is the conjunction of two independent claims, and we split it along that line:
-- H1 that the candidate value is attained, H2 that nothing below it is attained.

namespace OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

open Polynomial ENNReal Erdos1044

/-- Attainment: for every `n > 0` the polynomial `X ^ n - 1` is admissible of degree `n`, so its
`maxBoundaryLength` is one of the values realised by admissible polynomials of degree `n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  maxBoundaryLength (X ^ n - 1) ∈
    {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}

/-- Lower bound: every admissible polynomial of degree `n` has `maxBoundaryLength` at least
`maxBoundaryLength (X ^ n - 1)`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ M : ℝ≥0∞,
  M ∈ {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L} →
  maxBoundaryLength (X ^ n - 1) ≤ M

theorem main : H1 → H2 → type_of% @Erdos1044.erdos_1044.variants.fixed_degree := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1
