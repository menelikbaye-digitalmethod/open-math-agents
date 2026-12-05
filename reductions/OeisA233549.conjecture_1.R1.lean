import FormalConjectures.OEIS.«233549»

-- Reduction OeisA233549.conjecture_1.R1 of Partitions of n into p + q with (phi(p) phi(q))^4 + 1 prime — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The searched range, and the tail

`a n` counts the representations `n = p + q` with `q > 0`, `p` prime and
`(phi p * phi q) ^ 4 + 1` prime, and part (i) of the conjecture is `a n > 0` for
every `n > 2`.

The OEIS entry A233549 says of part (i): "Part (i) of the conjecture implies that
there are infinitely many primes of the form `x ^ 4 + 1`. We have verified it for
`n` up to `10 ^ 7`."

* `H1`: the statement for `2 < n ≤ 10 ^ 7`, the verified range. A finite check:
  for each `n` one pair has to be exhibited and two primality tests decided.
* `H2`: the statement for `n > 10 ^ 7`. The tail, which carries the content by the
  entry's own remark: part (i) implies infinitude of primes `x ^ 4 + 1`, so the
  tail is not reachable by computation.

Only part (i) is split here. Parts (ii) and (iii) of the entry are separate Lean
statements (`conjecture_2`, `conjecture_3`) and the entry's `10 ^ 7` verification is
stated for part (i) alone.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 7`.
-/

namespace OMA.R_OeisA233549_conjecture_1_R1

/-- The verified range: part (i) checked for `n` up to `10 ^ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 10000000 → 0 < OeisA233549.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n → 0 < OeisA233549.a n

theorem main : H1 → H2 → type_of% @OeisA233549.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA233549_conjecture_1_R1
