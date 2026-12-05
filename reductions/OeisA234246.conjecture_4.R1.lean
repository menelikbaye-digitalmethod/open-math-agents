import FormalConjectures.OEIS.«234246»

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Reduction OeisA234246.conjecture_4.R1 of A234246 — conjecture 4
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA234246.conjecture_4: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 60` has `0 < k < n` with `σ(k) + φ(n - k)` a square, for `n ≤ 460`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 460`. This is the open conjecture.
-/

namespace OMA.R_OeisA234246_conjecture_4_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 460 →
    ∃ k, 0 < k ∧ k < n ∧ IsSquare (σ 1 k + (n - k).totient)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → 460 < n →
    ∃ k, 0 < k ∧ k < n ∧ IsSquare (σ 1 k + (n - k).totient)

theorem main : H1 → H2 → type_of% @OeisA234246.conjecture_4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 460
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_OeisA234246_conjecture_4_R1
