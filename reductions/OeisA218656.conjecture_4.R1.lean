import FormalConjectures.OEIS.«218656»

-- Reduction OeisA218656.conjecture_4.R1 of Partitions 2n + 1 = x + y with x^4 + y^4 prime — conjecture 4
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The searched range, and the tail

The statement: for `n ≥ 1` outside `{2, 4}` there is `1 ≤ x ≤ n` with
`x ^ 16 + (2 n + 1 - x) ^ 16` prime, that is a partition of `2 n + 1` into two
sixteenth powers. The sequence `a` itself counts the partitions with `x ^ 4 + y ^ 4`
prime; this statement is the sixteenth-power variant, whose two exceptional `n`
the entry lists explicitly.

The OEIS entry A218656 records the computation for all the conjectures of this
family: "All conjectures verified for 2n+1 up to 10 ^ 6: no exceptions for
x^2 + y^2 and x^4 + y^4; exceptions 2n+1 = 7, 9, 55, 73, 75 and 105 for
x^8 + y^8; exceptions 2n+1 = 5 and 9 for x^16 + y^16" (Mauro Fiorentini, Sep 2023).

The two exceptions at `2 n + 1 = 5` and `2 n + 1 = 9` are exactly `n = 2` and
`n = 4`, which the statement excludes. So:

* `H1`: the statement for `n ≤ 499999`, which is `2 n + 1 ≤ 10 ^ 6`, the searched
  range. A finite check: one `x` per `n` and one decidable primality test.
* `H2`: the statement for `n > 499999`. The tail. The entry notes that the
  conjecture implies there are infinitely many primes of the form `x ^ 16 + 1`,
  so the tail is not a computation either.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `499999`.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1

/-- The searched range: all conjectures verified for `2 n + 1` up to `10 ^ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) → n ≤ 499999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The open tail past the searched range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) → 499999 < n →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → type_of% @OeisA218656.conjecture_4 := by
  intro h1 h2 n hn h_exc
  by_cases h : n ≤ 499999
  · exact h1 n hn h_exc h
  · exact h2 n hn h_exc (by omega)

end OMA.R_OeisA218656_conjecture_4_R1
