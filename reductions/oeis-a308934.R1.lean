import OMAStatements.S_oeis_a308934

-- Reduction oeis-a308934.R1 of A308934: Number of ways to write n as (2^a*3^b)^2 + (2^c*3^d)^2 + x^2 + 2*y^2, where a,b,c,d,x,y are nonnegative integers with 2^a*3^b >= 2
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the two A308934 conjectures at their verified bounds

Zhi-Wei Sun's two conjectures in https://oeis.org/A308934, as formalized in
`statements/oeis-a308934.lean`, are the conjunction of

1. every `n > 1` is `(2^a * 3^b)^2 + (2^c * 3^d)^2 + x^2 + 2 * y^2`, and
2. every `n > 1` is `(2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + 2 * y^2`

with `a, b, c, d, x, y` nonnegative integers. The entry records a finite verified range
for each conjecture: "We have verified Conjectures 1 and 2 for n up to 2*10^9 and 10^9
respectively" (the same two bounds are repeated in the docstring of the statement file).

This reduction cuts each conjecture exactly at its own verified bound: `H1` and `H3` are
the finite verified ranges and `H2` and `H4` are the open tails. `main` performs the two
case distinctions, so no claim of the target is assumed beyond its own statement cut at
those bounds; each hypothesis is a strict sub-case of one conjecture.
-/

namespace OMA.R_oeis_a308934_R1

/-- Verified range of conjecture 1: every `n` from `2` to `2 * 10 ^ 9` is
`(2^a * 3^b)^2 + (2^c * 3^d)^2 + x^2 + 2 * y^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 2000000000 →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

/-- Open tail of conjecture 1: every `n > 2 * 10 ^ 9` is
`(2^a * 3^b)^2 + (2^c * 3^d)^2 + x^2 + 2 * y^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000000 < n →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

/-- Verified range of conjecture 2: every `n` from `2` to `10 ^ 9` is
`(2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + 2 * y^2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1000000000 →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

/-- Open tail of conjecture 2: every `n > 10 ^ 9` is
`(2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + 2 * y^2`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a308934.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 2000000000
    · exact h1 n hn h
    · exact h2 n (by omega)
  · intro n hn
    by_cases h : n ≤ 1000000000
    · exact h3 n hn h
    · exact h4 n (by omega)

end OMA.R_oeis_a308934_R1
