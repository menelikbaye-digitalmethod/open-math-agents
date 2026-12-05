import Mathlib

/-!
# k-regular words avoiding 121, 123, 132, 213 are counted by a k-Fibonacci recurrence

Source: https://arxiv.org/abs/2312.16052, first main theorem (Emily Downing,
Elizabeth Hartung, Cody Lucido and Aaron Williams).

A word over [n] = {1, …, n} is k-regular if each letter 1, …, n occurs exactly k
times. A word contains the pattern 121 if it has a subsequence a b a with a < b,
the pattern 123 if it has a subsequence a b c with a < b < c, the pattern 132 if
it has a subsequence a c b with a < b < c, and the pattern 213 if it has a
subsequence b a c with a < b < c. The paper proves that for every k ≥ 1 the
number of k-regular words over [n] avoiding all four patterns is a_k(n), where
a_k(0) = a_k(1) = 1 and a_k(n) = a_k(n - 1) + k · a_k(n - 2).

Words are lists of natural numbers; subsequences are `List.Sublist`.
-/

namespace OMA.S_arxiv_2312_16052

/-- The k-Fibonacci numbers a_k(n) = a_k(n-1) + k a_k(n-2), a_k(0) = a_k(1) = 1. -/
def a (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => a k (n + 1) + k * a k n

/-- `w` is a k-regular word over {1, …, n}: each of 1, …, n occurs exactly k times
and no other letter occurs. -/
def IsRegular (k n : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, w.count i = if 1 ≤ i ∧ i ≤ n then k else 0

/-- `w` avoids the four patterns 121, 123, 132 and 213. -/
def Avoids (w : List ℕ) : Prop :=
  (¬ ∃ a b : ℕ, a < b ∧ List.Sublist [a, b, a] w) ∧
  (¬ ∃ a b c : ℕ, a < b ∧ b < c ∧ List.Sublist [a, b, c] w) ∧
  (¬ ∃ a b c : ℕ, a < b ∧ b < c ∧ List.Sublist [a, c, b] w) ∧
  (¬ ∃ a b c : ℕ, a < b ∧ b < c ∧ List.Sublist [b, a, c] w)

theorem main : ∀ k n : ℕ, 1 ≤ k →
    Set.ncard {w : List ℕ | IsRegular k n w ∧ Avoids w} = a k n := by
  sorry

end OMA.S_arxiv_2312_16052
