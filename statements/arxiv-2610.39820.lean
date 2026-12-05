import Mathlib

/-!
# Rational points of exact period three for x² + c

Source: https://arxiv.org/abs/2610.39820, Lemma 5.1 and Proposition 5.2 (Rational points of
exact period three for the quadratic family)

For f_c(x) = x² + c over ℚ, let x₀ have exact period 3, x₁ = f_c(x₀), x₂ = f_c(x₁), and put
u = x₀ + x₁, v = x₀ + x₂. As stated in the abstract, the period-3 condition reduces to
v = −1/(1 + u) (Lemma 5.1, with u ∉ {0, −1}). Proposition 5.2 gives the full parametrization:
for t ∈ ℚ ∖ {0, −1} put
c(t) = −(t⁶ + 2t⁵ + 4t⁴ + 8t³ + 9t² + 4t + 1)/(4t²(t + 1)²),
x₀(t) = (t³ + 2t² + t + 1)/(2t(t + 1)), x₁(t) = (t³ − t − 1)/(2t(t + 1)),
x₂(t) = −(t³ + 2t² + 3t + 1)/(2t(t + 1)). Then x₀(t), x₁(t), x₂(t) is a cycle of exact period 3
for f_{c(t)}, and conversely every rational point x₀ of exact period 3 for some f_c with
c ∈ ℚ arises as (c, x₀) = (c(t), x₀(t)) for a unique t ∈ ℚ ∖ {0, −1}.
-/

namespace OMA.S_arxiv_2610_39820

/-- The quadratic map f_c(x) = x² + c. -/
def f (c : ℚ) (x : ℚ) : ℚ := x ^ 2 + c

/-- The parameter c(t) of equation (5.2). -/
def cT (t : ℚ) : ℚ :=
  -(t ^ 6 + 2 * t ^ 5 + 4 * t ^ 4 + 8 * t ^ 3 + 9 * t ^ 2 + 4 * t + 1) / (4 * t ^ 2 * (t + 1) ^ 2)

/-- The cycle point x₀(t) of equation (5.3). -/
def x0T (t : ℚ) : ℚ := (t ^ 3 + 2 * t ^ 2 + t + 1) / (2 * t * (t + 1))

/-- The cycle point x₁(t) of equation (5.4). -/
def x1T (t : ℚ) : ℚ := (t ^ 3 - t - 1) / (2 * t * (t + 1))

/-- The cycle point x₂(t) of equation (5.5). -/
def x2T (t : ℚ) : ℚ := -(t ^ 3 + 2 * t ^ 2 + 3 * t + 1) / (2 * t * (t + 1))

theorem main :
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      x₀ + f c x₀ ≠ 0 ∧ x₀ + f c x₀ ≠ -1 ∧
        x₀ + f c (f c x₀) = -1 / (1 + (x₀ + f c x₀))) ∧
    (∀ t : ℚ, t ≠ 0 → t ≠ -1 →
      Function.minimalPeriod (f (cT t)) (x0T t) = 3 ∧ f (cT t) (x0T t) = x1T t ∧
        f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t) ∧
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      ∃! t : ℚ, t ≠ 0 ∧ t ≠ -1 ∧ c = cT t ∧ x₀ = x0T t) := by
  sorry

end OMA.S_arxiv_2610_39820
