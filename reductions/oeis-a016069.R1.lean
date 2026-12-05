import OMAStatements.S_oeis_a016069
import Mathlib

/-! # Reduction oeis-a016069.R1 - two-distinct-digit squares, table vs tail

The conjecture: for `n ≥ 34` the `n`-th `k` whose square has exactly two
distinct decimal digits equals `((n-1) % 3 + 1) * 10^((n+2)/3 - 7)`, i.e. the
terms are `{1, 2, 3} * 10^j` in order. Split at `n = 100`:

* `H1` : `34 ≤ n ≤ 100`, discharged term by term: for each such `n` the value
  `a n` is the `(n-1)`-th element of a decidable predicate, computable by
  finite enumeration, and the entries agree with the entry's data.
* `H2` : `n > 100`, the open tail: the `{1, 2, 3} * 10^j` family and nothing
  else. -/

namespace OMA.R_oeis_a016069_R1

/-- Table range: the formula holds for `34 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 34 ≤ n → n ≤ 100 →
    OMA.S_oeis_a016069.a n = ((n - 1) % 3 + 1) * 10 ^ ((n + 2) / 3 - 7)

/-- Tail: the formula holds for every `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    OMA.S_oeis_a016069.a n = ((n - 1) % 3 + 1) * 10 ^ ((n + 2) / 3 - 7)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016069.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a016069_R1
