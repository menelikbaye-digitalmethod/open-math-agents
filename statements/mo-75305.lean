import Mathlib

/-!
# Strict monotonicity of a parametric integral

Source: https://mathoverflow.net/questions/75305
Credit: Sudharsan Rajendiran

For an integer n > 0 and reals α > 0, β > 1, let
  g(α, x) = ∏_{i=0}^{n-1} (1 + α i) · (∑_{i=1}^{n} x_i^α)^(-1/α - n) · (∏_{i=1}^{n} x_i)^(α - 1)
for x ∈ ℝⁿ with all x_i > 0, and A = {x > 0 : ∑_i x_i^(1/β) > 1}. The asker wants to show that
I(α) = ∫_A g(α, x) dx is strictly monotonic in α; monotonicity is already proved, and the limits
as α → 0 and α → ∞ are n and n^β. Hence the claimed direction is strictly increasing.

Formalization conventions:
* We add the hypothesis n ≥ 2: for n = 1 one computes g(α, x) = x^(-2) and I(α) = 1 for every α,
  so the claim is only meaningful (and only true) for n ≥ 2.
* x ranges over Fin n → ℝ with Lebesgue measure; A requires every coordinate to be positive.
  Powers are real powers (`Real.rpow`).
* The claim: for every n ≥ 2 and β > 1, α ↦ I(α) is strictly increasing on (0, ∞).
  (Numerically, for n = 2, β = 2: I(0.3) ≈ 2.49, I(1) ≈ 3.57, I(4) ≈ 3.96, increasing towards 4.)
-/

namespace OMA.S_mo_75305

/-- The integrand g(α, x). -/
noncomputable def g (n : ℕ) (α : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i ∈ Finset.range n, (1 + α * i)) * (∑ i, x i ^ α) ^ (-1 / α - n) * (∏ i, x i) ^ (α - 1)

/-- The domain A = {x > 0 : ∑ x_i^(1/β) > 1}. -/
def A (n : ℕ) (β : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ 1 < ∑ i, x i ^ (1 / β)}

/-- The parametric integral I(α). -/
noncomputable def I (n : ℕ) (β α : ℝ) : ℝ :=
  ∫ x in A n β, g n α x

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ β : ℝ, 1 < β → StrictMonoOn (fun α => I n β α) (Set.Ioi 0) := by
  sorry

end OMA.S_mo_75305
