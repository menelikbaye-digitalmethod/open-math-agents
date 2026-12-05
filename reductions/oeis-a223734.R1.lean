import OMAStatements.S_oeis_a223734

-- Reduction oeis-a223734.R1 of A223734: sums of three nonzero coprime squares in exactly three ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223734: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `4075` is a term and no `n` with `4075 < n ≤ 6000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 185 terms are `≤ 4075`. Finite (a longer kernel computation).
* `H3`: no `n > 6000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223734_R1

open OMA.S_oeis_a223734

/-- Kernel-checkable: `4075` is a term, and no `n` with `4075 < n ≤ 6000` is. -/
def H1 : Prop :=
  IsTerm 4075 ∧ ∀ n : ℕ, 4075 < n → n ≤ 6000 → ¬ IsTerm n

/-- Finite: exactly 185 terms are `≤ 4075`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 4075 ∧ IsTerm n}.ncard = 185

/-- The open part: no term above `6000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → ¬ IsTerm n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a223734.main := by
  intro h1 h2 h3
  refine ⟨h1.1, h2, fun n hn => ?_⟩
  by_contra h
  by_cases hB : n ≤ 6000
  · exact h1.2 n (by omega) hB hn
  · exact h3 n (by omega) hn

end OMA.R_oeis_a223734_R1
