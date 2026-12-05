import OMAStatements.S_oeis_a223733

-- Reduction oeis-a223733.R1 of A223733: sums of three nonzero coprime squares in exactly two ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223733: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `1885` is a term and no `n` with `1885 < n ≤ 4000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 147 terms are `≤ 1885`. Finite (a longer kernel computation).
* `H3`: no `n > 4000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223733_R1

open OMA.S_oeis_a223733

/-- Kernel-checkable: `1885` is a term, and no `n` with `1885 < n ≤ 4000` is. -/
def H1 : Prop :=
  IsTerm 1885 ∧ ∀ n : ℕ, 1885 < n → n ≤ 4000 → ¬ IsTerm n

/-- Finite: exactly 147 terms are `≤ 1885`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 1885 ∧ IsTerm n}.ncard = 147

/-- The open part: no term above `4000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → ¬ IsTerm n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a223733.main := by
  intro h1 h2 h3
  refine ⟨h1.1, h2, fun n hn => ?_⟩
  by_contra h
  by_cases hB : n ≤ 4000
  · exact h1.2 n (by omega) hB hn
  · exact h3 n (by omega) hn

end OMA.R_oeis_a223733_R1
