import OMAStatements.S_oeis_a219842

-- Reduction oeis-a219842.R1 of A219842: Number of ways to write n as x+y (0<x<=y) with 2x*y+1 prime.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the two A219842 conjectures at their verified bound

The two claims of https://oeis.org/A219842, as formalized in `statements/oeis-a219842.lean`,
are the conjunction of

1. every `n > 1` is `x + y` with `0 < x <= y` and `2 * x * y + 1` prime, and
2. every `n > 357` is `x + y` with `x, y > 0` and `2 * x * y - 1`, `2 * x * y + 1` both prime.

The OEIS entry records a finite verified range covering both claims: "This conjecture has been
verified for n up to 10^8", and it states the two parts as one conjecture block.

This reduction cuts each claim exactly at that verified bound: `H1` and `H3` are the finite
verified ranges and `H2` and `H4` are the open tails. `main` performs the two case
distinctions, so no part of the target is assumed beyond its own claims cut at the bound;
each hypothesis is a strict sub-case of one claim.
-/

namespace OMA.R_oeis_a219842_R1

/-- Verified range of claim 1: every `n` from `2` to `10 ^ 8` is `x + y` with `0 < x <= y`
and `2 * x * y + 1` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

/-- Open tail of claim 1: every `n > 10 ^ 8` is `x + y` with `0 < x <= y` and
`2 * x * y + 1` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 100000000 < n →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

/-- Verified range of claim 2: every `n` from `358` to `10 ^ 8` is `x + y` with `x, y > 0`
and `2 * x * y - 1`, `2 * x * y + 1` both prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 357 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

/-- Open tail of claim 2: every `n > 10 ^ 8` is `x + y` with `x, y > 0` and
`2 * x * y - 1`, `2 * x * y + 1` both prime. -/
def H4 : Prop :=
  ∀ n : ℕ, 357 < n → 100000000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a219842.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 100000000
    · exact h1 n hn h
    · exact h2 n hn (by omega)
  · intro n hn
    by_cases h : n ≤ 100000000
    · exact h3 n hn h
    · exact h4 n hn (by omega)

end OMA.R_oeis_a219842_R1
