import OMAStatements.S_oeis_a230514

-- Reduction oeis-a230514.R1 of A230514: Number of ways to write n = a + b + c (0 < a <= b <= c) such that all the three numbers a*(a+1)-1, b*(b+1)-1, c*(c+1)-1 are Sophie
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230514: the range n ≤ 1000, and the open tail

The target says every `n > 5` is `a + b + c` with `0 < a ≤ b ≤ c` and `x (x + 1) - 1` a Sophie Germain prime for
`x = a, b, c`. This splits it at `n = 1000`.

* `H1` (finite, provable): `5 < n ≤ 1000`. Own computation: the `76` values `x < 1000` with `x (x + 1) - 1` a Sophie
  Germain prime (`2, 3, 5, 6, 9, 11, ...`) already give every such `n`, and the numbers to certify are below
  `2 * 10 ^ 6`.
* `H2` (open): every `n > 1000`. It implies infinitely many Sophie Germain primes of the form `x ^ 2 + x - 1`.

`main` combines them.
-/

namespace OMA.R_oeis_a230514_R1

/-- The range `5 < n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1000 →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1)

/-- Every `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230514.IsSophieGermain (a * (a + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (b * (b + 1) - 1) ∧
      OMA.S_oeis_a230514.IsSophieGermain (c * (c + 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230514.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1000
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230514_R1
