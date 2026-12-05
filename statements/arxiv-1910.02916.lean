import Mathlib

/-!
# The optimization problem of the upper tail example for a 3-graph

Source: https://arxiv.org/abs/1910.02916 (Yang P. Liu, Yufei Zhao, On the upper tail problem for random
hypergraphs, Example 3.9, label ex:quad)

> Therefore, we get that
> ρ_H(δ) = inf { 3c₁ + 3c_{1/2}² + c_{1/3}³ : 6c₁ + 3c₁² + 4c_{1/2}³ + 3c_{1/2}⁴ + c_{1/3}⁶ ≥ δ,
>                c_{1/2}, c_{1/3}, c₁ ∈ ℝ_{≥0} }
>        = min( √(9+3δ) − 3, √δ ),
> achieved by the triples (c₁, c_{1/2}, c_{1/3}) = ((√(9+3δ) − 3)/3, 0, 0) and
> (c₁, c_{1/2}, c_{1/3}) = (0, 0, δ^{1/6}) respectively.

What is stated: the explicit computation of the infimum in Example 3.9 (the second equality above),
for every real δ > 0 (the paper fixes a real δ > 0, Theorem 2.3), together with the claim that the
two triples are feasible and achieve √(9+3δ) − 3 and √δ respectively. The first equality, which
identifies the infimum with ρ_H(δ) from the conjectural framework of the paper, is not stated here.

Conventions: c1, c2, c3 stand for c₁, c_{1/2}, c_{1/3}; gain is the constraint function
6c₁ + 3c₁² + 4c_{1/2}³ + 3c_{1/2}⁴ + c_{1/3}⁶ and vol the objective 3c₁ + 3c_{1/2}² + c_{1/3}³;
feasibleVols δ is the set of values of vol at nonnegative triples with gain ≥ δ, and its infimum is
sInf in ℝ. δ^{1/6} is the real power Real.rpow and √ is Real.sqrt.
-/

namespace OMA.S_arxiv_1910_02916

/-- The constraint function `6c₁ + 3c₁² + 4c_{1/2}³ + 3c_{1/2}⁴ + c_{1/3}⁶`. -/
def gain (c1 c2 c3 : ℝ) : ℝ := 6 * c1 + 3 * c1 ^ 2 + 4 * c2 ^ 3 + 3 * c2 ^ 4 + c3 ^ 6

/-- The objective `3c₁ + 3c_{1/2}² + c_{1/3}³`. -/
def vol (c1 c2 c3 : ℝ) : ℝ := 3 * c1 + 3 * c2 ^ 2 + c3 ^ 3

/-- The values of the objective at the feasible nonnegative triples. -/
def feasibleVols (δ : ℝ) : Set ℝ :=
  {v | ∃ c1 c2 c3 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ δ ≤ gain c1 c2 c3 ∧ v = vol c1 c2 c3}

theorem main : ∀ δ : ℝ, 0 < δ →
    sInf (feasibleVols δ) = min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) ∧
    (δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 ∧
      vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3) ∧
    (δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) ∧ vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ) := by
  sorry

end OMA.S_arxiv_1910_02916
