import Mathlib

/-!
# A281900: first occurrence of each n in A281579

Source: https://oeis.org/A281900
Credit: @prbuckley

A281579 is the lexicographically earliest sequence of positive integers such
that, for every n ≥ 1, a(n) equals the length of the n-th run of consecutive
terms in arithmetic progression. Successive runs overlap in exactly one term:
the last term of the n-th run is the first term of the (n+1)-st. In the
construction, each such run is right-maximal (it cannot be extended by the
next term with the same common difference); this matches the entry's remark
that a(3) cannot be 2, as that would extend the first run.

A281900(n) is the least index at which n appears in A281579, or -1 if n never
appears. A comment conjectures that every integer ≥ 2 does appear (so the
index is always defined and the sequence is strictly increasing, as also
noted in the entry). We use 0-based indexing for the sequence itself; the
conjecture is independent of that shift.
-/

namespace OMA.S_oeis_a281900

/-- Starting index of the `n`-th run in `a`, 0-based. -/
def runStart (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => runStart a n + a n - 1

/-- The values of `a` on `[start, start + len)` form a right-maximal arithmetic
progression. -/
def IsRightMaximalAP (a : ℕ → ℕ) (start len : ℕ) : Prop :=
  0 < len ∧
    ∃ d : ℤ,
      (∀ i < len, (a (start + i) : ℤ) = a start + d * i) ∧
      (a (start + len) : ℤ) ≠ a start + d * len

/-- `a` has the self-describing overlapping-run property of A281579 (0-based). -/
def HasRunProperty (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ ∀ n, IsRightMaximalAP a (runStart a n) (a n)

/-- Lexicographically earliest positive sequence with `HasRunProperty`. -/
def IsA281579 (a : ℕ → ℕ) : Prop :=
  HasRunProperty a ∧
    ∀ b : ℕ → ℕ, HasRunProperty b →
      b = a ∨ ∃ k, a k < b k ∧ ∀ i < k, a i = b i

/-- Every integer `k ≥ 2` appears in A281579. -/
theorem main :
    ∃ a : ℕ → ℕ, IsA281579 a ∧ ∀ k, 2 ≤ k → ∃ i, a i = k := by
  sorry

end OMA.S_oeis_a281900
