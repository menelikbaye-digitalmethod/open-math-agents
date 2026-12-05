import Mathlib

/-!
# Special solutions of (1-p) * sum t^i = p * sum (1-t)^i
The question considers the equation (1-p) * sum_{i=0}^n t^i = p * sum_{i=0}^n (1-t)^i
for t in [0,1] and lists some observations about its solution t(n,p). This file
formalizes three of those observations, as statements that the stated values solve the
equation (over the reals): for every n >= 1, t = 1/2 solves it when p = 1/2; t = 1
solves it when p = (n+1)/(n+2); and for n = 1, t = 3p - 1 solves it for every p.
Uniqueness / monotonicity of the solution and the n = 2 formula are NOT formalized.

Source: https://mathoverflow.net/questions/187396
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_187396

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((1 - (1 / 2 : ℝ)) * ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), (1 - 1 / 2 : ℝ) ^ i) ∧
    ((1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) * ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i =
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ∑ i ∈ Finset.range (n + 1), (1 - 1 : ℝ) ^ i) ∧
    (∀ p : ℝ, (1 - p) * ∑ i ∈ Finset.range (1 + 1), (3 * p - 1) ^ i =
        p * ∑ i ∈ Finset.range (1 + 1), (1 - (3 * p - 1)) ^ i) := by sorry

end OMA.S_mo_187396
