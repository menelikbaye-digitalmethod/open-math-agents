import OMAStatements.S_oeis_a377182

-- Reduction oeis-a377182.R1 of A377182: Lexicographically earliest infinite sequence of distinct positive integers such that, for n > 2, a(n) shares a factor with a(n-2)
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A377182: existence of the lexicographically least valid sequence, and coverage

A sequence is `Valid` when it is injective and positive, its remainders `a i % a (i + 1)` are
pairwise distinct and `> 1`, and each `a (i + 2)` shares a factor with the remainder at `i`.

* `H1` (provable): some valid sequence is lexicographically least among all valid sequences.
  A valid sequence exists: `c i = 2 (i + 1)` is increasing, so its remainders are the terms
  themselves (distinct and `≥ 2`), and `2 ∣ gcd (c (i + 2), c i)`. Every clause of `Valid`
  involves at most four coordinates, so minimizing one coordinate at a time (`Nat.find` over the
  valid extensions of the current prefix) gives a valid limit sequence, and that limit is
  lexicographically least. This is the construction of PR #121502.
* `H2` (open core, the OEIS conjecture that the missing numbers are prime): the least valid
  sequence contains every composite number.
-/

namespace OMA.R_oeis_a377182_R1

open OMA.S_oeis_a377182

/-- Provable: the lexicographically least valid sequence exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, Valid a ∧ ∀ b, Valid b → a = b ∨ Earlier a b

/-- Open: the lexicographically least valid sequence contains every composite number. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ b, Valid b → a = b ∨ Earlier a b) →
    ∀ m : ℕ, 1 < m → ¬ m.Prime → ∃ i : ℕ, a i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377182.main := by
  rintro ⟨a, hv, hl⟩ h2
  exact ⟨a, hv, hl, h2 a hv hl⟩

end OMA.R_oeis_a377182_R1
