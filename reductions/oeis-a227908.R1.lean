import OMAStatements.S_oeis_a227908

-- Reduction oeis-a227908.R1 of A227908: Number of ways to write 2*n = p + q with p, q and (p-1)^2 + q^2 all prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a227908: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 643`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 643`. This is the open conjecture.
-/

namespace OMA.R_oeis_a227908_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → n ≤ 643 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → 643 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227908.main := by
  intro h1 h2 n hh0 hh1
  by_cases h : n ≤ 643
  · exact h1 n hh0 hh1 h
  · exact h2 n hh0 hh1 (by omega)

end OMA.R_oeis_a227908_R1
