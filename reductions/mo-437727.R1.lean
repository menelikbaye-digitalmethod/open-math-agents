import OMAStatements.S_mo_437727

-- Reduction mo-437727.R1 of primes concatenation sequence
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the starting values `x ≤ 48` from the open tail.

* `H1` says every start `2 ≤ x ≤ 48` reaches a prime: the home primes HP(2), ..., HP(48)
  (OEIS A037274). It is a finite computation. The chains pass through 116 composites, whose
  factorizations have to be certified, and end at primes of up to 22 digits
  (HP(48) = 6161791591356884791277).
* `H2` says every start `x ≥ 49` reaches a prime. It contains the famous open case `x = 49`,
  whose chain is not known to reach a prime.
-/

namespace OMA.R_mo_437727_R1

open OMA.S_mo_437727

/-- Every start `2 ≤ x ≤ 48` reaches a prime. -/
def H1 : Prop := ∀ x : ℕ, 1 < x → x ≤ 48 → ∃ n : ℕ, (step^[n] x).Prime

/-- The open tail: every start `x ≥ 49` reaches a prime. -/
def H2 : Prop := ∀ x : ℕ, 48 < x → ∃ n : ℕ, (step^[n] x).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_437727.main := by
  intro h1 h2 x hx
  by_cases h : x ≤ 48
  · exact h1 x hx h
  · exact h2 x (by omega)

end OMA.R_mo_437727_R1
