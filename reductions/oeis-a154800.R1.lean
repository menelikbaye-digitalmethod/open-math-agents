import OMAStatements.S_oeis_a154800

-- Reduction oeis-a154800.R1 of OEIS A154800: the pair of primes equidistant from and nearest to `n`
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a154800: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1003`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1003`. This is the open conjecture.
-/

namespace OMA.R_oeis_a154800_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 1003 →
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 1003 < n →
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154800.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 1003
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a154800_R1
