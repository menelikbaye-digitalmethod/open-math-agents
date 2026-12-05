import Mathlib

/-!
# Two-count interval representations of permutations

Biró, Kézdy and Lehel, *Two-count interval representation of a permutation*,
arXiv:2411.11133, Theorem 3.1.

A permutation `π` of `[n]` is written in one-line notation `π(1) π(2) ⋯ π(n)`; here
`π : Equiv.Perm (Fin n)` and `π i` is the entry in position `i`. An interval representation of
`π` is a family of intervals `[l_j, r_j]` (`j ∈ [n]`) with integral endpoints such that
`l_{π(1)} < ⋯ < l_{π(n)} < r_1 < ⋯ < r_n`: the right endpoints are in natural order and the
left endpoints are in the order given by the permutation. It is a `k`-count representation when
the intervals use at most `k` distinct lengths `r_j - l_j`.

The depth of `π` is the length of its longest decreasing subsequence. Theorem 3.1 states that a
permutation has a 2-count interval representation if and only if it has depth at most 2, that is,
no three positions `a < b < c` carry entries `π a > π b > π c`.
-/

namespace OMA.S_arxiv_2411_11133

/-- `l, r` is an interval representation of `π`: `l_{π(1)} < ⋯ < l_{π(n)} < r_1 < ⋯ < r_n`. -/
def IsIntervalRep {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n → ℤ) : Prop :=
  StrictMono (l ∘ π) ∧ StrictMono r ∧ ∀ i j, l i < r j

/-- `π` has an interval representation using at most `k` distinct interval lengths. -/
def IsKCount {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ l r : Fin n → ℤ, IsIntervalRep π l r ∧
    (Finset.univ.image fun j => r j - l j).card ≤ k

/-- `π` has depth at most 2: it has no decreasing subsequence of length 3. -/
def DepthAtMostTwo {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ π c < π b ∧ π b < π a

/-- Theorem 3.1 of arXiv:2411.11133: a permutation has a 2-count interval representation if and
only if its longest decreasing subsequences have length at most 2. -/
theorem main : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), IsKCount 2 π ↔ DepthAtMostTwo π := by
  sorry

end OMA.S_arxiv_2411_11133
