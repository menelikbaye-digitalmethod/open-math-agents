import FormalConjectures.OEIS.«236566»

-- Reduction OeisA236566.conjecture_1.R1 of Partitions of n into p + q with p, q and prime(p + 1) + 2 prime — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The searched range, and the tail

`a n` counts the representations of `n` as a sum of two primes `p` and `q` for
which `prime (p + 1) + 2` is prime as well, and part (i) of the conjecture is
`a n > 0` for every `n > 2`.

The OEIS entry A236566 says: "We have verified part (i) of the conjecture for `n`
up to `2 * 10 ^ 8`."

* `H1`: the statement for `2 < n ≤ 2 * 10 ^ 8`. The verified range. It is large,
  so the body does not pretend a kernel evaluation closes it: a proof of this
  half needs an efficient prime enumeration, not `decide`.
* `H2`: the statement for `n > 2 * 10 ^ 8`. The tail, which is where an argument
  would have to live, since the range already checked is enormous.

Part (ii) of the entry is `conjecture_2` here and is not part of this split; the
entry's `2 * 10 ^ 8` verification is stated for part (i).

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `2 * 10 ^ 8`.
-/

namespace OMA.R_OeisA236566_conjecture_1_R1

/-- The verified range: part (i) checked for `n` up to `2 * 10 ^ 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 200000000 → 0 < OeisA236566.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000000 < n → 0 < OeisA236566.a n

theorem main : H1 → H2 → type_of% @OeisA236566.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200000000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA236566_conjecture_1_R1
