import FormalConjectures.OEIS.«233864»

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Reduction OeisA233864.conjecture_2.R1 of A233864 — conjecture 2
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA233864.conjecture_2: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 0` has `0 < k < 2n` with `2n + σ(k)` prime, for `n ≤ 400`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 400`. This is the open conjecture.
-/

namespace OMA.R_OeisA233864_conjecture_2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 400 →
    ∃ k, 0 < k ∧ k < 2 * n ∧ Nat.Prime (2 * n + σ 1 k)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 400 < n →
    ∃ k, 0 < k ∧ k < 2 * n ∧ Nat.Prime (2 * n + σ 1 k)

theorem main : H1 → H2 → type_of% @OeisA233864.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_OeisA233864_conjecture_2_R1
