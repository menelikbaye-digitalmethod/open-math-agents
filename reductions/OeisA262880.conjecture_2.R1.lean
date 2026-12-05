import FormalConjectures.OEIS.«262880»

-- Reduction OeisA262880.conjecture_2 of Sums of a triangular number and three weighted cubes — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `n = T(w) + 2 x^3 + b y^3 + c z^3`

Conjecture (ii) in A262880: for each of the three coefficient pairs `(b, c)` in
`{(3,4), (3,6), (4,8)}`, every nonnegative `n` is `T(w) + 2 x^3 + b y^3 + c z^3` with `w, x, y, z >= 0`,
where `T(w) = w (w + 1) / 2`. For fixed `n` and a fixed pair this is a finite search over the four
variables, bounded by `T(w) <= n` and by the cube roots of `n / 2`, `n / b`, `n / c`.

I recomputed the sequence `a(n)` of the entry (the number of ways with `w > 0`, `0 <= x <= y`, `z >= 0`
of `T(w) + x^3 + y^3 + 2 z^3 = n`, a different form from the conjecture's) for `n <= 200` and it
agrees with the OEIS b-file (10000 terms) term by term, so `T`, the cube powers and the range of the
variables are read as the entry means them. Then I ran this conjecture's test for all three pairs over
every `n = 0..200000`, by marking the set of values `2 x^3 + b y^3 + c z^3 <= 200000` in a bit mask and
shifting it by each triangular number `T(w) <= 200000`: every `n` in that range is covered for every
one of the three pairs (the largest triangular needed is `T(59)` for `(3,4)`, `T(75)` for `(3,6)` and
`T(77)` for `(4,8)`).

What stays open is uniformity in `n`. The conjecture asks for a representation of every nonnegative
integer by an indefinite-ish cubic-plus-triangular form; the variables are bounded only by `n` itself,
so the statement is a local-to-global assertion about a four-variable cubic form for which no
representation theorem (no circle-method or escalator argument) is available, and no finite
computation covers all `n`.

* `H1` (checked range): every `n <= 200000` has such `w, x, y, z` for every pair in `pairs2`. Finite:
  the bit-mask coverage described above, one pass per pair.
* `H2` (the open tail): every `n > 200000` has such `w, x, y, z` for every pair in `pairs2`. This is
  the whole difficulty: no theorem represents every sufficiently large integer by this form.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA262880_conjecture_2_R1

/-- The checked range: every `n <= 200000` is `T(w) + 2 x^3 + b y^3 + c z^3` with `w, x, y, z >= 0`
for every pair `(b, c)` in `pairs2` (exhaustive bit-mask coverage of `n = 0..200000`). -/
def H1 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs2 → ∀ n : ℕ, n ≤ 200000 →
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

/-- The open tail: every `n > 200000` is `T(w) + 2 x^3 + b y^3 + c z^3` with `w, x, y, z >= 0` for
every pair `(b, c)` in `pairs2`. Nothing is known here: no theorem represents every sufficiently
large integer by this cubic-plus-triangular form. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs2 → ∀ n : ℕ, 200000 < n →
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

theorem main : H1 → H2 → type_of% @OeisA262880.conjecture_2 := by
  intro h1 h2 p hp n
  by_cases h : n ≤ 200000
  · exact h1 p hp n h
  · exact h2 p hp n (Nat.lt_of_not_le h)

end OMA.R_OeisA262880_conjecture_2_R1
