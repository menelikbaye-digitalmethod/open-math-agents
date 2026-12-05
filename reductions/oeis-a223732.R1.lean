import OMAStatements.S_oeis_a223732

-- Reduction oeis-a223732.R1 of A223732: sums of three nonzero coprime squares in exactly one way
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223732: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `793` is a term and no `n` with `793 < n ≤ 3000` is one. Finite, proved in the Lean kernel.
* `H2`: no `n > 3000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223732_R1

open OMA.S_oeis_a223732

/-- Kernel-checkable: `793` is a term, and no `n` with `793 < n ≤ 3000` is. -/
def H1 : Prop :=
  IsTerm 793 ∧ ∀ n : ℕ, 793 < n → n ≤ 3000 → ¬ IsTerm n

/-- The open part: no term above `3000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → ¬ IsTerm n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223732.main := by
  intro h1 h2
  refine ⟨h1.1, fun n hn => ?_⟩
  by_contra h
  by_cases hB : n ≤ 3000
  · exact h1.2 n (by omega) hB hn
  · exact h2 n (by omega) hn

end OMA.R_oeis_a223732_R1
