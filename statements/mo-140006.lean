import Mathlib

open MeasureTheory

namespace OMA.S_mo_140006

/-- The rising factorial (Pochhammer symbol) `(r)_n = r (r + 1) ... (r + n - 1)`. -/
def pochhammerReal (r : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (r + (k : ℝ))

/-- The Gauss hypergeometric series `₂F₁(a, b; c; x)`. -/
noncomputable def hypergeometric2F1 (a b c x : ℝ) : ℝ :=
  ∑' n : ℕ, (pochhammerReal a n * pochhammerReal b n) /
    (pochhammerReal c n * (n.factorial : ℝ)) * x ^ n

/-- The generalized hypergeometric series `₃F₂(a₁, a₂, a₃; b₁, b₂; x)`. -/
noncomputable def hypergeometric3F2 (a₁ a₂ a₃ b₁ b₂ x : ℝ) : ℝ :=
  ∑' n : ℕ, (pochhammerReal a₁ n * pochhammerReal a₂ n * pochhammerReal a₃ n) /
    (pochhammerReal b₁ n * pochhammerReal b₂ n * (n.factorial : ℝ)) * x ^ n

/--
MathOverflow 140006: A definite integral related to hypergeometric function.

For all real parameters `α > 1` and `A < 1`:
1. The definite integral
   `∫ x in (0, 1), x ^ (α - 1) * (1 - x) ^ (-A) * ₂F₁(1 - A, α - 1 - A; α - A; x)`
   equals the convergent series
   `∑' n : ℕ, (α - 1)_n / ((α - A)_n * (α + n))`,
   equivalently `(1 / α) * ₃F₂(1, α - 1, α; α - A, α + 1; 1)`.
2. At `A = 0` (`α > 1`), the integral evaluates to `1`.
3. At `A = -1` (`α > 1`), the integral evaluates to
   `α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + n) ^ 2)`.
4. At `A = -1` and `α = 2`, the integral evaluates to `4 - π ^ 2 / 3`.
-/
theorem main :
    (∀ (α A : ℝ), 1 < α → A < 1 →
      Summable (fun n : ℕ =>
        pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
        (∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
        (1 / α) * hypergeometric3F2 1 (α - 1) α (α - A) (α + 1) 1) ∧
    (∀ (α : ℝ), 1 < α →
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * hypergeometric2F1 1 (α - 1) α x) = 1) ∧
    (∀ (α : ℝ), 1 < α →
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) * hypergeometric2F1 2 α (α + 1) x) =
        α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2)) ∧
    ((∫ x in Set.Ioo (0 : ℝ) 1,
        x * (1 - x) * hypergeometric2F1 2 2 3 x) = 4 - Real.pi ^ 2 / 3) := by
  sorry

end OMA.S_mo_140006
