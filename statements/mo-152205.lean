import Mathlib
/-! # Associated Legendre functions with complex degree at large order
https://mathoverflow.net/questions/152205

Write `z=(x-1)/(x+1)`. The associated Legendre equation in this coordinate is
`z² y'' + z y' - (μ²/4 + ν(ν+1) z/(1-z)²)y = 0`. With ν=-1/2+ip,
μ=1-N/2 and `y=leading*NORMALIZED`, the regular factor satisfies
`z f''+(N/2)f'+(p²+1/4)f/(1-z)²=0`, `f(0)=1`. The recurrence is its
Frobenius recurrence; the gamma factor is the standard normalization of P.
-/
namespace OMA.S_mo_152205
noncomputable def coeff (N : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -(p^2+1/4) / (((k:ℝ)+1)*(k+(N:ℝ)/2)) * ∑ i : Fin (k+1), ((k:ℝ)+1-i.val) * coeff N p i.val
termination_by k => k
decreasing_by exact i.isLt
noncomputable def leading (N : ℕ) (x : ℝ) : ℝ := ((x-1)/(x+1)) ^ (((N:ℝ)-2)/4) / Real.Gamma (N/2)
/-- Regular-series definition of P_{-1/2+ip}^{1-N/2}(x) for x>1, N≥2. -/
noncomputable def conicalP (N : ℕ) (p x : ℝ) := leading N x * ∑' k, coeff N p k * ((x-1)/(x+1))^k
open Filter Topology
theorem main : ∀ x p : ℝ, 1 < x → 0 < p → Tendsto (fun N : ℕ => conicalP N p x / leading N x) atTop (𝓝 1) := by sorry
end OMA.S_mo_152205
