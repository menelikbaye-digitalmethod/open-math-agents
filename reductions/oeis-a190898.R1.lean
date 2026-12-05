import OMAStatements.S_oeis_a190898

-- Reduction oeis-a190898.R1 of A190898: between consecutive positive squares there is an odd prime p with (n/p) = 1.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a190898: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `0 < n ≤ 500`. A finite statement, proved in the Lean kernel from a
  packed table of prime witnesses (trial-division primality, Euler's criterion for the Legendre symbol).
* `H2`: the same for every `n > 500`. This is the open conjecture.
-/

namespace OMA.R_oeis_a190898_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 500 →
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n →
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190898.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a190898_R1
