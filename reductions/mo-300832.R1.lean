import OMAStatements.S_mo_300832

-- Reduction mo-300832.R1: every n > 1 is a² + b² + 3^c + 5^d.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mo-300832: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 10000`. A finite statement, proved in the Lean kernel from a packed
  witness table.
* `H2`: the same for every `n > 10000`. This is the open conjecture.
-/

namespace OMA.R_mo_300832_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

theorem main : H1 → H2 → type_of% @OMA.S_mo_300832.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mo_300832_R1
