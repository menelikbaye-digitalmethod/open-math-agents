import Mathlib

/-!
Source: https://mathoverflow.net/questions/321676
Credit: @joaonevess

The question defines f(x₁,…,xₙ) = ∏ᵢ₌₁ⁿ ∏ⱼ₌ᵢⁿ (1 − ∏ₖ₌ᵢʲ xₖ) on
[-1,1]ⁿ, quotes the estimate f ≤ 2^⌊(n+1)/2⌋, and asks:
In the end, I do not get an exhaustive explanation of the estimate from
the paper: is there some step or detail that I am missing?

The authors answer by linking their alternative proof in
https://arxiv.org/abs/2101.06163. Its first theorem gives the exact maximum.
The statement gives the bound for every point of the cube and its
attainment with all coordinates in {-1,0,1}, the reduction discussed in
the question. The determinant representation motivates the question.
The theorem uses the product that the question defines as f.

Coordinates are zero-indexed and only the first n values of x matter.
An interval with endpoints i < j starts at coordinate i and ends before j.
Natural division by two represents the floor in the exponent.
-/

namespace OMA.S_mo_321676

open Finset

def intervalProduct (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∏ k ∈ Ico i j, x k

def pohstProduct (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ j ∈ range (n + 1), ∏ i ∈ range j, (1 - intervalProduct x i j)

theorem main :
    ∀ n : ℕ,
      (∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Set.Icc (-1 : ℝ) 1) →
        pohstProduct n x ≤ 2 ^ ((n + 1) / 2)) ∧
      ∃ x : ℕ → ℝ, (∀ i < n, x i = -1 ∨ x i = 0 ∨ x i = 1) ∧
        pohstProduct n x = 2 ^ ((n + 1) / 2) := by
  sorry

end OMA.S_mo_321676
