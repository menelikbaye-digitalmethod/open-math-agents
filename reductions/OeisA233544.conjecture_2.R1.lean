import FormalConjectures.OEIS.«233544»

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Reduction OeisA233544.conjecture_2.R1 of A233544 — conjecture 2
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA233544.conjecture_2: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 1` is `k + m` with `k, m > 0` and `σ(k)^2 + φ(m)` prime, for `n ≤ 401`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 401`. This is the open conjecture.
-/

namespace OMA.R_OeisA233544_conjecture_2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 401 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 401 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

theorem main : H1 → H2 → type_of% @OeisA233544.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 401
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_OeisA233544_conjecture_2_R1
