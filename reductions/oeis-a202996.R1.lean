import OMAStatements.S_oeis_a202996

-- Reduction oeis-a202996.R1 of A202996: Least prime q such that prime(n)^2 - q^2 - 1 and prime(n)^2 - q^2 + 1 are twin primes or 0 if no solution.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a202996: the range n ≤ 100, and the open tail

The target says that for every `n > 6`, with `p = prime(n)`, some prime `q` makes `p ^ 2 - q ^ 2 - 1` and
`p ^ 2 - q ^ 2 + 1` twin primes. This splits it at `n = 100`.

* `H1` (finite, provable): `6 < n ≤ 100`. Explicit witnesses `q ≤ 173` exist, and `p ≤ 541`, so all numbers involved
  are below `3 * 10 ^ 5` (own computation: witnesses exist for every `6 < n ≤ 300`).
* `H2` (open): every `n > 100`. This is a twin-prime-type statement for the values `p ^ 2 - q ^ 2 ± 1`.

`main` combines them.
-/

namespace OMA.R_oeis_a202996_R1

/-- The range `6 < n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 100 → ∃ q : ℕ, q.Prime ∧
    ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 - 1).Prime ∧
    ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 + 1).Prime

/-- Every `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ q : ℕ, q.Prime ∧
    ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 - 1).Prime ∧
    ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202996.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a202996_R1
