import FormalConjectures.OEIS.«219838»

-- Reduction OeisA219838.conjecture_2 of Partitions of $n$ into $x + y$ with $(xy)^2 + xy + 1$ prime — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for the twin pair `(xy)^2 + xy - 1`, `(xy)^2 + xy + 1`

Conjecture 2 in A219838: every `n > 1157` is `x + y` with `x`, `y > 0` such that `(x y)^2 + x y - 1`
and `(x y)^2 + x y + 1` are both prime. Writing `m = x y`, the two numbers are `m^2 + m - 1` and
`m^2 + m + 1`, a twin pair at distance 2; for fixed `n` this is a finite search over the products
`m = x (n - x)`, `0 < x <= n / 2`.

I recomputed the sequence `a(n)` of the entry (the number of `x` with `1 <= x <= n / 2` and
`(x (n - x))^2 + x (n - x) + 1` prime, the plus member alone, a weaker condition than this
conjecture's) for `n <= 400` and it agrees with the OEIS b-file (10000 terms) term by term, so `n`,
`x + y` and the product `x y` are read as the entry means them. Then I ran this conjecture's test over
every `n = 1158..5000` and every `n` there has a witness (the largest smallest witness is `x = 1365`
at `n = 4462`, where `xy = 4227405` and the twin pair is `17870957261429`, `17870957261431`).

What stays open is uniformity in `n`. Both members are quadratics in `m = x (n - x)`, and for a fixed
`n` the products `x (n - x)` form a sparse set of size about `n / 2`; there is no theorem producing a
twin prime pair among the values `m^2 + m ± 1` for `m` in such a set, and the conjecture asserts one
for every `n > 1157`.

* `H1` (checked range): every `n` with `1157 < n <= 5000` has such `x`, `y`. Finite: for each `n` a
  scan of `x = 1 .. n / 2` with exact primality tests of `m^2 + m - 1` and `m^2 + m + 1`.
* `H2` (the open tail): every `n > 5000` has such `x`, `y`. This is the whole difficulty: no theorem
  produces even one twin prime pair among the quadratic values attached to the products `x (n - x)`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA219838_conjecture_2_R1

/-- The checked range: every `n` with `1157 < n <= 5000` is `x + y` with `x`, `y > 0` such that
`(x y)^2 + x y - 1` and `(x y)^2 + x y + 1` are both prime (exhaustive scan for every `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1157 < n → n ≤ 5000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime ((x * y) ^ 2 + x * y - 1) ∧ Nat.Prime ((x * y) ^ 2 + x * y + 1)

/-- The open tail: every `n > 5000` is `x + y` with `x`, `y > 0` such that `(x y)^2 + x y - 1` and
`(x y)^2 + x y + 1` are both prime. Nothing is known here: no theorem produces a twin prime pair among
these quadratic values. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime ((x * y) ^ 2 + x * y - 1) ∧ Nat.Prime ((x * y) ^ 2 + x * y + 1)

theorem main : H1 → H2 → type_of% @OeisA219838.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA219838_conjecture_2_R1
