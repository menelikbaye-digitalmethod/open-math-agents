import Mathlib

/-! Source: https://mathoverflow.net/questions/166285 -/

open Filter
open scoped Topology

namespace OMA.S_mo_166285

/-- The largest integer radius at most (n) for which all terms beyond
degree (n) are bounded by one at twice that radius. -/
noncomputable def radius (a : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun (r : ℕ) =>
    ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1).sup id

noncomputable def approximation (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * (radius a n : ℝ) ^ k

/-- If an everywhere-convergent real power series has a finite limit at
positive infinity, coefficient-defined finite polynomial evaluations recover it. -/
theorem main : ∀ (a : ℕ → ℝ) (L : ℝ), (∀ x : ℝ, Summable fun k => a k * x ^ k) →
    Tendsto (fun x : ℝ => ∑' k, a k * x ^ k) atTop (𝓝 L) →
    Tendsto (approximation a) atTop (𝓝 L) := by sorry

end OMA.S_mo_166285
