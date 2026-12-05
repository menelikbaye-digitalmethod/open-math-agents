import FormalConjectures.OEIS.«191004»

-- Reduction OeisA191004.conjecture_1.R1 of Number of ways to write n = p + q + (n mod 2)q with a Jacobi symbol condition
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where Sun's Goldbach-and-Lemoine refinement stops being computed

`OeisA191004.a n` counts the representations `n = p + q + (n % 2) * q` with `p` an
odd prime and `q <= n / 2` a prime carrying a Jacobi-symbol condition: `(q / n)`
for odd `n`, and `((q + 1) / 2 / (n + 1))` for even `n`. The conjecture is that
this count is positive for every `n > 5`. It implies both Goldbach's conjecture
and Lemoine's conjecture, so no argument is available for it.

The OEIS entry A191004 records the extent of the computation: a comment by
Zhi-Wei Sun states that the conjecture is verified for `n` up to `10 ^ 9`, and
nothing is recorded past that point.

The split below cuts the statement where the published computation stops:

* `H1` is the published range, `a n > 0` for `5 < n <= 10 ^ 9`. Discharging it is a
  finite check of the representation count at each `n` in the range, not an
  argument.
* `H2` is the open tail, `a n > 0` for `n > 10 ^ 9`. This carries the content: at
  every large `n` it produces a prime `p` with `n - p` (or `n - 2q`) a prime of
  prescribed quadratic character, which is out of reach while Goldbach itself is
  open.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 9`.
-/

namespace OMA.R_OeisA191004_conjecture_1_R1

/-- The published range: the entry states that the conjecture is verified for `n`
up to `10 ^ 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 10 ^ 9 → 0 < OeisA191004.a n

/-- The open tail: nothing is recorded past the published range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n → 0 < OeisA191004.a n

theorem main : H1 → H2 → type_of% @OeisA191004.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10 ^ 9
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA191004_conjecture_1_R1
