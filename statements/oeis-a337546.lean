import Mathlib

/-!
# OEIS A337546: binary sequence minimizing final repetitions

Source: https://oeis.org/A337546
Credit: Sudharsan Rajendiran

A337546 is the binary sequence with a(1) = 0; thereafter a(n) ∈ {0, 1} is chosen so as to minimize
the largest integer `T` such that a(1), ..., a(n) ends with some (nonempty) word repeated `T` times,
and, if 0 and 1 give the same `T`, so as to minimize the length of the longest word repeated `T` times
at the end. The entry states the conjectures: 1. the sequence is cubefree; 2. the density of 0's
exists and equals 1/2; 3. the sequence is recurrent and mirror invariant. We state all of these as a
conjunction.

Conventions: words are `List ℕ`. `maxRep w` is the largest `T` such that `w = v ++ u ^ T` for some
word `v` and nonempty word `u` (concatenation of `T` copies), and `maxLen w` is the largest length of
such a `u` for `T = maxRep w`. The choice compares the pairs `(maxRep, maxLen)` lexicographically;
the entry does not say what to do if both choices give equal pairs, and we then take 0 (numerically
this never happens in the first 700 terms, which reproduce the listed data). `word k` is
`[a(1), ..., a(k+1)]`, and `a n` (offset 1) is read from it. `seg i L` is the factor
`a(i), ..., a(i+L-1)`. Cubefree: no factor of the form `u u u` with `u` nonempty. Recurrent: every
factor occurs at arbitrarily large positions. Mirror invariant: the reversal of every factor is a
factor. The density is the limit of `#{1 ≤ i ≤ n : a(i) = 0} / n`.
-/

namespace OMA.S_oeis_a337546

/-- `w` ends with the nonempty word `u` repeated `T` times. -/
def EndsWithRep (w u : List ℕ) (T : ℕ) : Prop :=
  u ≠ [] ∧ ∃ v : List ℕ, w = v ++ (List.replicate T u).flatten

/-- The largest number `T` of final consecutive repetitions of a nonempty word in `w`. -/
noncomputable def maxRep (w : List ℕ) : ℕ := sSup {T : ℕ | ∃ u, EndsWithRep w u T}

/-- The length of the longest word repeated `maxRep w` times at the end of `w`. -/
noncomputable def maxLen (w : List ℕ) : ℕ :=
  sSup {k : ℕ | ∃ u, EndsWithRep w u (maxRep w) ∧ u.length = k}

/-- `x` is strictly better (smaller) than `y` in the lexicographic order on `(T, length)`. -/
def Better (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- The pair `(maxRep, maxLen)` of a word. -/
noncomputable def score (w : List ℕ) : ℕ × ℕ := (maxRep w, maxLen w)

open Classical in
/-- `word k = [a(1), ..., a(k+1)]`. -/
noncomputable def word : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    if Better (score (word k ++ [1])) (score (word k ++ [0])) then word k ++ [1] else word k ++ [0]

/-- A337546(n) for `n ≥ 1` (the value at `0` is junk). -/
noncomputable def a (n : ℕ) : ℕ := (word (n - 1)).getD (n - 1) 0

/-- The factor `a(i), ..., a(i+L-1)`. -/
noncomputable def seg (i L : ℕ) : List ℕ := (List.range L).map fun j => a (i + j)

theorem main :
    (∀ i L : ℕ, 1 ≤ i → 1 ≤ L → ¬ ∀ j < 2 * L, a (i + j) = a (i + j + L)) ∧
    Filter.Tendsto
      (fun n : ℕ => ((((Finset.Icc 1 n).filter fun i => a i = 0).card : ℝ) / n))
      Filter.atTop (nhds (1 / 2)) ∧
    (∀ i L N : ℕ, 1 ≤ i → ∃ k, N ≤ k ∧ seg k L = seg i L) ∧
    (∀ i L : ℕ, 1 ≤ i → ∃ k, 1 ≤ k ∧ seg k L = (seg i L).reverse) := by
  sorry

end OMA.S_oeis_a337546
