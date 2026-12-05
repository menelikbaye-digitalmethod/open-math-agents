import Mathlib

open Filter

namespace OMA.S_arxiv_2208_14359

noncomputable def approximation (A : ℕ → ℤ) (B : ℕ → ℕ) (n : ℕ) : ℝ :=
  (A n : ℝ) / (B n : ℝ)

/-- Conjecture C3 on logarithmically normalized approximation of nonquadratic algebraic reals. -/
theorem main :
    ∀ a : ℝ, IsAlgebraic ℚ a → 2 < (minpoly ℚ a).natDegree →
      ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (approximation A B) atTop (nhds a) →
          Tendsto (fun n : ℕ =>
            |a - approximation A B n| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
            atTop atTop := by
  sorry

end OMA.S_arxiv_2208_14359
