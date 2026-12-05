import Mathlib

/-!
# OEIS A369818: the sixth term of the greedy B_n set

Source: https://oeis.org/A369818
Credit: Sudharsan Rajendiran

A369818(n) (offset 1) is the sixth term of the greedy B_n set of natural numbers: the set
`{0, 1, n+1, n^2+n+1, A369817(n), a(n)}` is the lexicographically first set of 6 nonnegative
integers such that all sums of `n` of its elements (repetitions allowed, order ignored) are distinct.
Kevin O'Bryant (arXiv:2312.10910) conjectured that `a(6n+i)` is a quartic polynomial sequence with
lead term `(1/3)n^4` for each `i` in `{1, 2, 3, 5, 6, 10}`.

Reading chosen: for each such `i` there is a polynomial `P` over `ℚ` of degree exactly 4 with
`a(6m+i) = P(m)` for all `m ≥ 0`. The lead term `(1/3)n^4` refers to the size of `a` at its own
argument, i.e. `a(N) = N^4/3 + O(N^3)` along each class; as a polynomial in `m` this is the leading
coefficient `6^4/3 = 432`. The literal reading with leading coefficient `1/3` in `m` contradicts the
data, while the chosen reading matches all 47 listed terms (each class has 7 or 8 data points). The
offset `i = 10` (rather than 4) reflects that `a(4)` does not lie on the polynomial of its class.

Conventions: a finite set `S` of naturals is a B_n set if any two multisets of size `n` with elements
in `S` and equal sums are equal. The greedy set is built by repeatedly adding the least natural number
larger than all chosen ones that keeps the B_n property; since subsets of B_n sets are B_n sets,
this is the lexicographically first such set.
-/

namespace OMA.S_oeis_a369818

/-- `S` is a B_n set: sums of `n` elements of `S` (with repetition, as multisets) are distinct. -/
def IsBn (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = n → Multiset.card t = n → (∀ x ∈ s, x ∈ S) →
    (∀ x ∈ t, x ∈ S) → s.sum = t.sum → s = t

/-- The first `k` terms (in increasing order) of the greedy B_n set of natural numbers. -/
noncomputable def greedy (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let L := greedy n k
    L ++ [sInf {m : ℕ | (∀ x ∈ L, x < m) ∧ IsBn n (insert m L.toFinset)}]

/-- A369818(n): the sixth term of the greedy B_n set. -/
noncomputable def a (n : ℕ) : ℕ := (greedy n 6).getD 5 0

/-- O'Bryant's conjecture: along each listed progression `6m + i`, `a` is a quartic polynomial in
`m` whose leading coefficient is `6^4/3 = 432` (lead term `N^4/3` in the argument `N = 6m + i`). -/
theorem main : ∀ i ∈ ({1, 2, 3, 5, 6, 10} : Finset ℕ), ∃ P : Polynomial ℚ,
    P.natDegree = 4 ∧ P.leadingCoeff = 432 ∧ ∀ m : ℕ, (a (6 * m + i) : ℚ) = P.eval (m : ℚ) := by
  sorry

end OMA.S_oeis_a369818
