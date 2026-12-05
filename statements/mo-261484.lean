import Mathlib

/-!
# Convergence of a sequence involving a truncated exponential

Source: https://mathoverflow.net/questions/261484
-/

open Filter
open scoped Topology

namespace OMA.S_mo_261484

noncomputable def expPartial (x : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ)

noncomputable def weight (γ : ℝ) (k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) / γ ^ (2 * k + 1)

noncomputable def numerator (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    weight γ k * (1 - Real.exp (-(γ / n)) * expPartial (γ / n) (2 * k + 1))

noncomputable def denominator (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    weight γ k * (Real.exp (-(γ / n)) * expPartial (γ / n) (2 * k + 1))

/-- The ratio in the question, raised to its index, converges to zero.
Only the positive indices affect the limit. -/
theorem main :
    ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n : ℕ => (numerator γ n / denominator γ n) ^ n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_261484
