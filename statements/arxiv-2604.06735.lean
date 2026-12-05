import Mathlib

/-!
# Ascent sequences avoiding all five length-4 patterns 0101, 0102, 0112, 0120, 0121

Source: arXiv:2604.06735 (Qi Liu, Sergey Kitaev, Philip B. Zhang), Theorem 5.3.
Credit: @marcusbuffett

A sequence `x 0, …, x (n - 1)` of natural numbers is an ascent sequence when `x 0 = 0` and every
later entry `x i` is at most one more than the number of ascents of the prefix
`x 0, …, x (i - 1)`, an ascent being a position `j` with `x j < x (j + 1)`.

A sequence contains a pattern `p` of length `4` when it has a subsequence of length `4` that is
order-isomorphic to `p`: there are positions `f 0 < f 1 < f 2 < f 3` such that
`x (f a) < x (f b)` exactly when `p a < p b`.

The paper enumerates the ascent sequences avoiding subsets of the five patterns
`0101, 0102, 0112, 0120, 0121`; its Theorem 5.3 says that, for `n ≥ 1`, exactly `(n - 1)² + 1`
ascent sequences of length `n` avoid all five.
-/

namespace OMA.S_arxiv_2604_06735

/-- The number of ascents of the prefix `x 0, …, x (k - 1)`: positions `i` with `i + 1 < k` and
`x i < x (i + 1)`. -/
def ascents {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    ∃ j : Fin n, j.val = i.val + 1 ∧ j.val < k ∧ x i < x j)).card

/-- `x` is an ascent sequence: it starts with `0`, and each later entry is at most one more than
the number of ascents before it. -/
def IsAscentSeq {n : ℕ} (x : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, (i.val = 0 → x i = 0) ∧ (0 < i.val → x i ≤ ascents x i.val + 1)

/-- `x` contains the pattern `p` of length `4`. -/
def Contains {n : ℕ} (x : Fin n → ℕ) (p : Fin 4 → ℕ) : Prop :=
  ∃ f : Fin 4 → Fin n, StrictMono f ∧ ∀ a b, x (f a) < x (f b) ↔ p a < p b

/-- The five patterns `0101, 0102, 0112, 0120, 0121`. -/
def patterns : List (Fin 4 → ℕ) :=
  [![0, 1, 0, 1], ![0, 1, 0, 2], ![0, 1, 1, 2], ![0, 1, 2, 0], ![0, 1, 2, 1]]

/-- arXiv:2604.06735, Theorem 5.3: for `n ≥ 1` there are exactly `(n - 1)² + 1` ascent
sequences of length `n` avoiding all five patterns `0101, 0102, 0112, 0120, 0121`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Set.ncard {x : Fin n → ℕ | IsAscentSeq x ∧ ∀ p ∈ patterns, ¬ Contains x p} =
      (n - 1) ^ 2 + 1 := by
  sorry

end OMA.S_arxiv_2604_06735
