import OMAStatements.S_oeis_a063790

/-!
# Reduction of A063790 (a twin prime pair between `n ^ 2` and `(n + 1) ^ 2` for `n > 122`)

`OMA.S_oeis_a063790.main` is Greathouse's question answered affirmatively. We split the range:

* `H1`: the statement for `122 < n ≤ 20000`. A finite computation: the step proof finds, in the Lean
  kernel, the least twin pair above `n ^ 2` for each `n` and certifies both primes (up to about
  `4 * 10 ^ 8`) by a gcd with a least common multiple.
* `H2`: the statement for every `n > 20000`. This is the open part; it implies Legendre's conjecture
  beyond `20000`, and no proof is known.
-/

namespace OMA.R_oeis_a063790_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 122 < n → n ≤ 20000 →
    ∃ p : ℕ, n ^ 2 < p ∧ p + 2 < (n + 1) ^ 2 ∧ p.Prime ∧ (p + 2).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n →
    ∃ p : ℕ, n ^ 2 < p ∧ p + 2 < (n + 1) ^ 2 ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063790.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a063790_R1
