import Mathlib

/-!
# Steinhaus' problem with odd denominators only

Source: https://mathoverflow.net/questions/152722
Credit: @ethduke

The question: Steinhaus asked for real numbers x_1, x_2, ... such that x_1 lies in [0, 1), x_1 and
x_2 lie in different ones of the intervals [0, 1/2), [1/2, 1), x_1, x_2, x_3 lie in different ones
of [0, 1/3), [1/3, 2/3), [2/3, 1), and so on; the asker recalls that at most 17 such points exist
(M. Warmus, J. Number Theory 8 (1976)). The question generalizes this to odd denominators only:
how long can a sequence x_1, x_2, ..., x_N be such that x_1 lies in [0, 1), each of x_1, x_2, x_3
lies in a different one of the intervals [0, 1/3), [1/3, 2/3), [2/3, 1), each of x_1, ..., x_5
lies in a different one of the five intervals [k/5, (k+1)/5) (k = 0, ..., 4), and so on, for every
odd number n of terms and the n intervals [k/n, (k+1)/n) (k = 0, ..., n - 1)?

Answer stated: 37. The statement says that 37 is the greatest odd N for which x_1, ..., x_N exist
with the property at every odd level n = 1, 3, ..., N.

How the question is encoded:
- A sequence is `x : ℕ → ℝ`; its terms are `x 1, ..., x N` (the values `x 0` and `x i` for `i > N`
  play no role).
- Level `n` (`Spread x n`): each of `x 1, ..., x n` lies in `[0, 1)`, and no two of them lie in the
  same interval `[k/n, (k+1)/n)`. The interval holding a point `y` of `[0, 1)` is the one with
  `k = ⌊n * y⌋`, so different intervals means different values of `⌊n * x i⌋`. In particular the
  terms are pairwise distinct; no separate distinctness condition is needed. By the pigeonhole
  principle this is the same as asking that each of the n intervals holds one of x 1, ..., x n,
  the second form the asker gives for Steinhaus' problem.
- The levels are the odd numbers `n` with `1 ≤ n ≤ N`, as in the question (1, 3, 5, ...).
- Length. The question lists one condition per odd level n, on the first n terms, and asks how
  long the sequence can be. As in Steinhaus' original problem, where the answer 17 is both the
  number of points and the last level, the length N is the last level reached, so N is odd here.
  A term after the last odd level would be constrained by nothing: if even lengths were counted,
  the answer would be 38 only because x_38 can be anything once x_1, ..., x_37 work. The
  statement therefore takes the greatest odd N (`IsGreatest` over odd N).
- Existence of a sequence of every odd length N ≤ 37 follows, since the conditions for a length N
  include those for every shorter length.

There are no asks left out. The original Steinhaus problem (answer 17) and the asker's other
attempted generalizations are background and are not asked here.

The question had no answer and no accepted answer when read (2026-11-29 UTC). The answer and the
proof given for this statement (an explicit sequence of 37 rationals and an exhaustive search
checked by the Lean kernel) are this submission's own.
-/

namespace OMA.S_mo_152722

/-- Level `n` of the problem: each of `x 1, …, x n` lies in `[0, 1)`, and different terms lie in
different intervals `[k/n, (k+1)/n)`. The interval holding `x i` is the one with
`k = ⌊n * x i⌋`. -/
def Spread (x : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, x i ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, ⌊(n : ℝ) * x i⌋ = ⌊(n : ℝ) * x j⌋ → i = j

theorem main :
    IsGreatest {N : ℕ | Odd N ∧ ∃ x : ℕ → ℝ, ∀ n ∈ Finset.Icc 1 N, Odd n → Spread x n} 37 := by
  sorry

end OMA.S_mo_152722
