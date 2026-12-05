import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_429976

/-- Numerator and denominator of the convergent with `n` partial numerators
of the generalized continued fraction `1 + b 0 / (1 + b 1 / (1 + ⋯))`. -/
def convergentPair (b : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1 + b 0, 1)
  | n + 2 =>
    let p := convergentPair b (n + 1)
    let q := convergentPair b n
    (p.1 + b (n + 1) * q.1, p.2 + b (n + 1) * q.2)

/-- MathOverflow 429976 asks whether the specified leading expansion forces
convergence. Real analyticity in `1/n` at zero specifies a regular expansion,
with an arbitrary finite cubic coefficient. -/
theorem main :
    ∀ b : ℕ → ℝ, (∀ n, b n ≠ 0) → (∀ n, (convergentPair b n).2 ≠ 0) →
      (∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ ∀ n, b n = a ((n : ℝ)⁻¹)) →
      (∃ c : ℝ, Tendsto (fun n : ℕ =>
        (n : ℝ)^3 * (b n + 1/4 + 1/(16 * (n : ℝ)^2))) atTop (𝓝 c)) →
      ∃ L : ℝ, Tendsto (fun n => (convergentPair b n).1 / (convergentPair b n).2)
        atTop (𝓝 L) := by
  sorry

end OMA.S_mo_429976
