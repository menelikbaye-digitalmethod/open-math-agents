import Mathlib

/-!
# Golomb rulers with real marks

Source: arXiv:2611.22656 (Esther Notik), the general bounds stated in the abstract.
Credit: @marcusbuffett

A real ruler with `n` marks is a list of real marks `x 0, …, x (n - 1)` such that every
difference `x j - x i` with `i < j` is at least `1` and any two such differences, taken over two
different pairs of marks, are at least `1` apart. Its length is `x (n - 1) - x 0`, and `G_R(n)` is
the least length of a real ruler with `n` marks. An integer Golomb ruler (integer marks in
increasing order whose pairwise differences are all distinct) is a real ruler, so
`G_R(n) ≤ G_Z(n)`.

The abstract states `n (√n - 1)² ≤ G_R(n) ≤ G_Z(n)` for every `n`. Below, the lower bound is
stated for every real ruler (which is the same as the bound on the least length), and the upper
bound as the fact that every integer Golomb ruler is a real ruler.
-/

namespace OMA.S_arxiv_2611_22656

/-- `x 0, …, x (n - 1)` are the marks of a real ruler with `n` marks: every difference is at least
`1`, and the differences of two different pairs of marks are at least `1` apart. -/
def IsRealRuler (n : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i j, i < j → j < n → 1 ≤ x j - x i) ∧
  (∀ i j k l, i < j → j < n → k < l → l < n → (i, j) ≠ (k, l) →
    1 ≤ |(x j - x i) - (x l - x k)|)

/-- `a 0, …, a (n - 1)` are the marks of an integer Golomb ruler with `n` marks: the marks
increase and the pairwise differences are distinct. -/
def IsGolombRuler (n : ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ i j, i < j → j < n → a i < a j) ∧
  (∀ i j k l, i < j → j < n → k < l → l < n → a j - a i = a l - a k → i = k ∧ j = l)

/-- The bounds `n (√n - 1)² ≤ G_R(n) ≤ G_Z(n)` of arXiv:2611.22656: every real ruler with `n`
marks has length at least `n (√n - 1)²`, and every integer Golomb ruler is a real ruler. -/
theorem main :
    (∀ (n : ℕ) (x : ℕ → ℝ), IsRealRuler n x →
      (n : ℝ) * (Real.sqrt n - 1) ^ 2 ≤ x (n - 1) - x 0) ∧
    (∀ (n : ℕ) (a : ℕ → ℤ), IsGolombRuler n a → IsRealRuler n (fun i => (a i : ℝ))) := by
  sorry

end OMA.S_arxiv_2611_22656
