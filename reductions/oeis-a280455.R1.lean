import OMAStatements.S_oeis_a280455

-- Reduction oeis-a280455.R1 of A280455: Number of ways to write n as x*(3x-1)/2 + y*(3y+1)/2 + p(z), where x,y,z are nonnegative integers with z > 0, and p(.) is the part
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the A280455 conjecture at its verified bound

The conjecture of https://oeis.org/A280455, part (i), as formalized in
`statements/oeis-a280455.lean`, states that every `n > 0` is
`x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + p(z)` with `x, y` nonnegative, `z > 0` and `p(z)`
the number of partitions of `z` (`Fintype.card (Nat.Partition z)`).

The OEIS entry records a finite verified range for this exact claim: "At the author's request,
Prof. Qing-Hu Hou at Tianjin Univ. has verified part (i) of the above conjecture for `n` up to
`10^9`."

This reduction cuts the claim exactly at that verified bound: `H1` is the finite verified
range and `H2` is the open tail. `main` performs the case distinction, so nothing is assumed
beyond the target's own statement cut at the bound; each hypothesis is a strict sub-case of it.
-/

namespace OMA.R_oeis_a280455_R1

/-- Verified range: every `n` from `1` to `10 ^ 9` is `x * (3 * x - 1) / 2 +
y * (3 * y + 1) / 2 + p(z)` with `x, y` nonnegative and `z > 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000000000 →
    ∃ x y z : ℕ, 0 < z ∧
      n = x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + Fintype.card (Nat.Partition z)

/-- Open tail: every `n > 10 ^ 9` is `x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + p(z)` with
`x, y` nonnegative and `z > 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1000000000 < n →
    ∃ x y z : ℕ, 0 < z ∧
      n = x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + Fintype.card (Nat.Partition z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280455.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000000
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_oeis_a280455_R1
