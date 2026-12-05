import FormalConjectures.OEIS.«219838»

-- Reduction OeisA219838.conjecture_1.R1 of Partitions of n into x + y with (xy)^2 + xy + 1 prime — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The searched range, and the tail

`a n` counts the `1 ≤ x ≤ n / 2` for which `(x (n - x)) ^ 2 + x (n - x) + 1` is
prime, and the conjecture is `a n > 0` for every `n > 1`.

The OEIS entry A219838 states: "This has been verified for `n` up to `10 ^ 8`. It
implies that there are infinitely many primes of the form `x ^ 2 + x + 1`."

* `H1`: the statement for `1 < n ≤ 10 ^ 8`, the verified range. A finite check
  over `n / 2` values of `x` per `n`. The range is large, so a machine proof of
  this half needs an evaluator that handles the primality tests efficiently
  rather than a kernel evaluation of the whole range.
* `H2`: the statement for `n > 10 ^ 8`. The tail. The entry's remark shows the
  tail is the content: the conjecture implies that `x ^ 2 + x + 1` is prime for
  infinitely many `x`, which is open.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 8`.
-/

namespace OMA.R_OeisA219838_conjecture_1_R1

/-- The verified range: the conjecture checked for `n` up to `10 ^ 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100000000 → 0 < OeisA219838.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → 0 < OeisA219838.a n

theorem main : H1 → H2 → type_of% @OeisA219838.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA219838_conjecture_1_R1
