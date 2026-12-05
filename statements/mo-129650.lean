import Mathlib

/-!
# Bounds on a correlation through correlations with an intermediate variable

Source: https://mathoverflow.net/questions/129650
Credit: @koolkao

## The problem (as the source states it)

Suppose I have samples of three random variables $X_1$, $X_2$, and $X_3$ (each a column vector
of dimensions $(n, 1)$). If I have already computed 2 correlations $c_{1,2} = cor(X_1, X_2)$ and
$c_{1,3} = cor(X_1, X_3)$, what can I say about the remaining correlation
$c_{2,3} = cor(X_2, X_3)$? It seems like I should be able to place upper and lower bounds
$b_1 \le c_{2,3} \le b_2$. The correlation is computed by
$$cor(a, b) = \frac{n\sum a_i b_i - \sum a_i \sum b_i}
  {\sqrt{n\sum a_i^2 - (\sum a_i)^2}\sqrt{n\sum b_i^2 - (\sum b_i)^2}}.$$

## Formalization notes

* A sample of length `n` is a vector `x : Fin n → ℝ`. The sample correlation `cor x y` is the
  Pearson correlation `(∑ (x i - x̄)(y i - ȳ)) / √(∑ (x i - x̄)² · ∑ (y i - ȳ)²)`, where `x̄` is the
  sample mean. Multiplying numerator and denominator by `n` gives the source's formula.
* The correlation is only defined when both samples are nonconstant (otherwise the denominator
  is `0`), so the three samples are required to be nonconstant (`Nonconst x`: two entries
  differ).
* `R n a b` is the set of all values of `c₂₃` that occur for samples of length `n` with
  `c₁₂ = a` and `c₁₃ = b`. The answer in the comments is
  `ab - √((1 - a²)(1 - b²)) ≤ c₂₃ ≤ ab + √((1 - a²)(1 - b²))`, with every value in between
  attained. `main` states both parts: the bounds hold for every `n`, `a`, `b`, and for
  `n ≥ 4` and `a, b ∈ [-1, 1]` the set `R n a b` is exactly this interval.
* The hypothesis `n ≥ 4` is needed for the second part: the centered samples lie in the
  `(n - 1)`-dimensional space of vectors with zero sum, and three vectors with arbitrary angles
  need three dimensions. For `n = 3` only the two endpoints are attainable. For `|a| > 1` or
  `|b| > 1` the set `R n a b` is empty, consistent with the first part.
-/

namespace OMA.S_mo_129650

/-- The sample mean of `x`. -/
noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The sum of products of deviations from the means. -/
noncomputable def sdev {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

/-- The sample (Pearson) correlation of `x` and `y`. -/
noncomputable def cor {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sdev x y / Real.sqrt (sdev x x * sdev y y)

/-- The sample `x` is not constant. -/
def Nonconst {n : ℕ} (x : Fin n → ℝ) : Prop := ∃ i j, x i ≠ x j

/-- The possible values of `cor X₂ X₃` given `cor X₁ X₂ = a` and `cor X₁ X₃ = b`. -/
def R (n : ℕ) (a b : ℝ) : Set ℝ :=
  {c | ∃ x₁ x₂ x₃ : Fin n → ℝ, Nonconst x₁ ∧ Nonconst x₂ ∧ Nonconst x₃ ∧
    cor x₁ x₂ = a ∧ cor x₁ x₃ = b ∧ cor x₂ x₃ = c}

theorem main :
    (∀ (n : ℕ) (a b : ℝ), R n a b ⊆
      Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
        (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))) ∧
    (∀ (n : ℕ), 4 ≤ n → ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1,
      R n a b = Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
        (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))) := by
  sorry

end OMA.S_mo_129650
