import OMAReductions.R_OeisA262403_conjecture_2_R1

-- Reduction OeisA262403.conjecture_2.R1.H2.R1 of step OeisA262403.conjecture_2.R1.H2
-- Credit: @perturbedmuffin

/-!
Separate the finite range of the step from its open tail, at `n = 727`, the largest listed index
and the bound already covered by the merged certificate of `OeisA262403.conjecture_2.R1.H1`
(prime counts at the triangular numbers up to `T(727) = 264628`).

* `H1` is the step for `4 < n ≤ 727`. It is a finite check: every one of the 714 unlisted `n` in
  this range has two different decompositions `π(T(n)) = π(T(k)) + π(T(m))` with `1 < k < m < n`,
  so `a n ≥ 2`.
* `H2` is the open core: no `n > 727` has exactly one decomposition.
-/

namespace OMA.R_OeisA262403_conjecture_2_R1_H2_R1

/-- The step for `4 < n ≤ 727`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 727 → OeisA262403.a n = 1 →
    n ∈ ({5, 6, 7, 10, 12, 32, 38, 445, 727} : Finset ℕ)

/-- The open tail: no `n > 727` has exactly one decomposition. -/
def H2 : Prop := ∀ n : ℕ, 727 < n → OeisA262403.a n ≠ 1

theorem main : H1 → H2 → OMA.R_OeisA262403_conjecture_2_R1.H2 := by
  intro h1 h2 n hn ha
  by_cases hle : n ≤ 727
  · exact h1 n hn hle ha
  · exact absurd ha (h2 n (by omega))

end OMA.R_OeisA262403_conjecture_2_R1_H2_R1
