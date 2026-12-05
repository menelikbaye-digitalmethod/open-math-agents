import Mathlib

namespace OMA.S_arxiv_2511_01992

open MeasureTheory Set

/-- `cfMap [a₁, …, aₙ] y = [0; a₁, …, aₙ + y] = 1 / (a₁ + 1 / (a₂ + ⋯ + 1 / (aₙ + y)))`. -/
noncomputable def cfMap : List ℕ → ℝ → ℝ
  | [], y => y
  | a :: l, y => 1 / ((a : ℝ) + cfMap l y)

/-- The fundamental interval `I(a)` of a string `a = (a₁, …, aₙ)` of positive integers: the set of
numbers `[0; a₁, …, aₙ + y]` with `0 ≤ y < 1`, that is, the numbers in `[0, 1]` whose continued
fraction expansion begins with `a₁, …, aₙ`. -/
def fundInterval (a : List ℕ) : Set ℝ :=
  cfMap a '' Ico 0 1

/-- Theorem 1 of arXiv:2511.01992 (characterization of the Gauss–Kuzmin measure). Let `S` be an
infinite set of positive integers and let `μ` be a probability measure on `[0, 1]` with
continuous density `f`, so that `μ(I) = ∫_I f`. If `μ(I(a)) = μ(I(reverse a))` for every string
`a` of positive integers whose length lies in `S`, then `f(x) = 1 / (log 2 · (1 + x))` on
`[0, 1]`, that is, `μ` is the Gauss–Kuzmin measure. -/
theorem main :
    ∀ (S : Set ℕ), S.Infinite → (∀ n ∈ S, 0 < n) →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) →
        ∫ x in Icc (0 : ℝ) 1, f x = 1 →
        (∀ a : List ℕ, a.length ∈ S → (∀ k ∈ a, 0 < k) →
          ∫ x in fundInterval a, f x = ∫ x in fundInterval a.reverse, f x) →
        ∀ x ∈ Icc (0 : ℝ) 1, f x = 1 / (Real.log 2 * (1 + x)) := by
  sorry

end OMA.S_arxiv_2511_01992
