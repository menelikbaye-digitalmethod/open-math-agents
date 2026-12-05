import OMAStatements.S_oeis_a377236

-- Reduction oeis-a377236.R1 of A377236: The mod value of the consecutive pairs of terms in A377182.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a377236: existence of the lexicographically least valid sequence, and the remainder core

The target asks for a lexicographically least valid sequence (this is A377182) whose consecutive remainders
`a i % a (i + 1)` (this is A377236) take every value above `1`. This splits it into its two independent halves.

* `H1` (existence): some valid sequence is lexicographically least among all valid sequences. This is a real
  lemma, not an assumption of the conjecture: every clause of `Valid` involves only finitely many coordinates
  (injectivity of the terms and of the remainders pairwise, positivity per term, the remainder and gcd
  conditions at `i` only the terms `i, i + 1, i + 2`). So the coordinatewise minimum over valid extensions of the
  current prefix is again valid and lexicographically least, once one valid sequence is known. One is explicit:
  `a i = 2 * i + 2` (increasing, so each remainder is the term itself, and consecutive-but-one terms are even).
* `H2` (the open core): the remainders of a lexicographically least valid sequence take every value above `1`.
  This is the conjecture of the OEIS entry; it is open.

`main` combines them.
-/

namespace OMA.R_oeis_a377236_R1

/-- Existence: some valid sequence is lexicographically least among all valid sequences. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, OMA.S_oeis_a377236.Valid a ∧
    ∀ b, OMA.S_oeis_a377236.Valid b → a = b ∨ OMA.S_oeis_a377236.Earlier a b

/-- The remainder core: the remainders of a lexicographically least valid sequence take every value above 1. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a377236.Valid a →
    (∀ b, OMA.S_oeis_a377236.Valid b → a = b ∨ OMA.S_oeis_a377236.Earlier a b) →
      ∀ m : ℕ, 1 < m → ∃ i : ℕ, OMA.S_oeis_a377236.remainder a i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377236.main := by
  rintro ⟨a, ha, hlex⟩ h2
  exact ⟨a, ha, hlex, h2 a ha hlex⟩

end OMA.R_oeis_a377236_R1
