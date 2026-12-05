import OMAStatements.S_mo_334474

-- Reduction mo-334474.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mo-334474: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_mo_334474_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1000 → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_334474.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mo_334474_R1
