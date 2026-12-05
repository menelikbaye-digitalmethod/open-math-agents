import Mathlib

/-!
# Binary arrays that pairwise agree in exactly `k` positions (small cases)

The question: given `m` binary arrays of length `n` such that any two of them have exactly `k`
positions (same index) where they agree, how many such configurations of the `m` arrays are
there, in terms of `m, n, k`? (Without the restriction there are `2^(m*n)`.)

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only finite special cases, not a formula: the number of ordered `m`-tuples of
  arrays for `(m, n, k) = (2, 3, 2), (3, 4, 2), (3, 4, 3), (2, 5, 3), (2, 6, 4)`.
* Configurations are ordered tuples `Fin m → Fin n → Bool` (arrays may be repeated only if
  that is consistent with `k` agreements, i.e. when `k = n`); `agree a b` is the number of
  positions where the two arrays are equal.
* Controls: the example of the question (`m = 2, n = 3, k = 2`) has `24 = 8 * 3` configurations.

Source: https://mathoverflow.net/questions/310870
-/

namespace OMA.S_mo_310870

/-- Number of positions where the arrays `a` and `b` agree. -/
def agree {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => a i = b i)).card

/-- Number of ordered `m`-tuples of binary arrays of length `n`, any two of which agree in
exactly `k` positions. -/
def count (m n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin m → Fin n → Bool =>
    ∀ i j : Fin m, i < j → agree (t i) (t j) = k)).card

theorem main :
    count 2 3 2 = 24 ∧ count 3 4 2 = 384 ∧ count 3 4 3 = 0 ∧
    count 2 5 3 = 320 ∧ count 2 6 4 = 960 := by sorry

end OMA.S_mo_310870
