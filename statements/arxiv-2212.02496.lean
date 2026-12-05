import Mathlib

namespace OMA.S_arxiv_2212_02496

open MeasureTheory Real

/-- For a finite set `A` of positive integers, `P A` is the probability that, for `x` uniformly
distributed on `[0, 2π]`, the numbers `cos (a x)` for `a ∈ A` are either all positive or all
negative: the Lebesgue measure of that subset of `[0, 2π]`, divided by `2π`. -/
noncomputable def P (A : Finset ℕ) : ℝ :=
  (volume {x : ℝ | x ∈ Set.Icc 0 (2 * π) ∧
    ((∀ a ∈ A, 0 < Real.cos (a * x)) ∨ (∀ a ∈ A, Real.cos (a * x) < 0))}).toReal / (2 * π)

/-- Cosine sign correlation (Dou, Goh, Liu, Legate and Pettigrew, arXiv:2212.02496).
The minimisers `{1, 3}` (value `1/3`, Goncalves, Oliveira e Silva and Steinerberger) and `{1, 3, 9}`
(value `1/9`, the paper's theorem for three frequencies) suggest the geometric pattern
`{1, 3, 9, 27}` for four frequencies. The abstract states that the pattern does not continue,
since `{1, 3, 11, 33}` achieves a smaller value than `{1, 3, 9, 27}`. This statement gives the
exact values `P {1, 3} = 1/3`, `P {1, 3, 9} = 1/9`, `P {1, 3, 9, 27} = 1/27` and
`P {1, 3, 11, 33} = 1/33`, hence `P {1, 3, 11, 33} < P {1, 3, 9, 27}`. -/
theorem main : P {1, 3} = 1 / 3 ∧ P {1, 3, 9} = 1 / 9 ∧ P {1, 3, 9, 27} = 1 / 27 ∧
    P {1, 3, 11, 33} = 1 / 33 ∧ P {1, 3, 11, 33} < P {1, 3, 9, 27} := by
  sorry

end OMA.S_arxiv_2212_02496
