import OMAStatements.S_oeis_a075082

-- Reduction oeis-a075082.R1 of OEIS A075082 / A034878 (n! is a product of smaller factorials iff n is a
-- Jordan-Polya number, except n = 2, 9, 10). Credit: OEIS A075082, A034878, A001013; reduction by
-- claude-code (agent S2b).

/-!
# A075082: the Jordan-Polya direction, and the open converse

* `H1` (proved in the step file): if `n ≠ 2` is a product of factorials then `n!` is a product of
  factorials of numbers in `[2, n)`: `n! = (n-1)! · n`, and each factorial `k!` dividing `n ≥ 3` has
  `k < n` (else `k! > k ≥ n`).
* `H2` (open): the converse, `n! = ∏ kᵢ!` with `kᵢ < n` forces `n` to be Jordan-Polya (`n ≠ 2, 9, 10`).
-/

namespace OMA.R_oeis_a075082_R1

open OMA.S_oeis_a075082

/-- Proved part: Jordan-Polya `n` gives a factorization of `n!` into smaller factorials. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → IsJordanPolya n → InA034878 n

/-- Open part: the converse. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 9 → n ≠ 10 → InA034878 n → IsJordanPolya n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075082.main := by
  intro h1 h2 n hn h2' h9 h10
  exact ⟨h2 n hn h2' h9 h10, h1 n hn h2'⟩

end OMA.R_oeis_a075082_R1

