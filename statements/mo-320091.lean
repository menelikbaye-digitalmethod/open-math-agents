import Mathlib

/-!
# Does the likelihood of these tables exist?

Source: https://mathoverflow.net/questions/320091
Credit: @lucataco

The question. A table on `n` elements is a binary operation on an `n`-element set, pictured as an
`n × n` matrix whose rows, columns and entries are taken from the same set. The question defines:
if a table on `n` elements has the property that there is a subset of `k` elements such that the
set of `k^2` products has at most `k` elements, then the table is called `k`-deficient. The
likelihood of a property of tables is defined there as the limiting ratio, as `n` grows, of the
number of `n × n` tables with the property over the number of all `n × n` tables.

The question is about `k = 2`. It gives a formula for the number `S` of tables on `n` elements
that are not 2-deficient: the sum, over all `n`-tuples of elements (the diagonal of the table), of
the product over the pairs of distinct coordinates of the weight `(n-1)(n-2)` if the two values
are equal and `(n-2)(n+2)` otherwise. It then asks three things:
1. is the ratio `S / n^(n^2)` monotonic in `n` for all `n > 5`;
2. (the question of the title) does the limiting value exist;
3. if it does exist, what is the actual value. (The asker adds: if you prove to me the value for
   tables that are not 2-deficient, I can derive the value for tables that are 2-deficient.)
The opening line guesses: probably it does, and may be a number near `e^(-3/2)` for 2-deficient
tables.

Status on the page: one answer (answer 320259), by the asker Gerhard Paseman himself, which says
of itself that it does not answer the question. It bounds the fraction of tables that are not
2-deficient from above by about `e^(-2)` and, through the inequality between the arithmetic and
the geometric mean, from below by about `e^(-7/2)`; in other words it gives a lower bound
`1 - e^(-2)` and an upper bound `1 - e^(-7/2)` for the likelihood of 2-deficient tables. Whether
the limit exists, and its value, are left open on the page. The answer stated here (the limit
exists and is equal to the upper bound of that answer) and its proof are ours.

What `main` states: questions 2 and 3. The ratio of the number of 2-deficient tables on `n`
elements to the number of all tables on `n` elements converges as `n → ∞`, and its limit is
`1 - e^(-7/2)` (about 0.9698). Equivalently, the ratio `S / n^(n^2)` of the question, which is the
ratio for the tables that are not 2-deficient, converges to `e^(-7/2)` (about 0.0302): the two
ratios add up to `1` for every `n`. The number `e^(-3/2)` of the guess does occur, as one of two
factors: `S / n^(n^2)` is the product of `(1 - 4/n^2)^(n(n-1)/2)`, which tends to `e^(-2)`, and of
the average, over all `n^n` diagonals, of `((n-1)/(n+2))^c`, where `c` is the number of pairs of
equal diagonal entries; that average tends to `e^(-3/2)`.

Encoding.
* `Table n` is the type of binary operations on `Fin n`; `T i j` is the product of `i` and `j`,
  the entry in row `i` and column `j`.
* `Deficient k T` is the definition of the question, word for word: there is a set `s` of `k`
  elements of `Fin n` (`s.card = k`) such that the set of the products `T a b` with `a, b ∈ s`
  (the image of `s ×ˢ s`) has at most `k` elements.
* The two counts are `Nat.card` of the subtype of 2-deficient tables and `Nat.card` of the type of
  all tables (the latter is `n^(n^2)`), both cast to the reals. Their ratio is a real number, and
  the limit is taken along the natural numbers `n` tending to infinity (`Filter.atTop`). The
  small values of `n` play no role in a limit; for `n = 0` there is one (empty) table and it is
  not 2-deficient.
* `main` does not use the formula for `S`: it is stated with the definition of 2-deficiency
  itself. The proof file derives the formula of the question from that definition.

Not stated here: question 1 (whether the ratio is monotonic in `n` for all `n > 5`), and the
background of the question (Murskii's theorem, `k`-deficiency for `k ≥ 3`).
-/

namespace OMA.S_mo_320091

/-- A table on `n` elements: a binary operation on `Fin n`. `T i j` is the entry in row `i` and
column `j`, that is, the product of `i` and `j`. -/
abbrev Table (n : ℕ) : Type := Fin n → Fin n → Fin n

/-- `T` is `k`-deficient: there is a subset `s` of `k` elements such that the set of the `k^2`
products `T a b` with `a, b ∈ s` has at most `k` elements. -/
def Deficient (k : ℕ) {n : ℕ} (T : Table n) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧
    (Finset.image (fun p : Fin n × Fin n => T p.1 p.2) (s ×ˢ s)).card ≤ k

theorem main :
    Filter.Tendsto
      (fun n : ℕ => (Nat.card {T : Table n // Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-(7 / 2)))) := by
  sorry

end OMA.S_mo_320091
