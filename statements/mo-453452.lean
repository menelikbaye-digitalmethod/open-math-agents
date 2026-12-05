import Mathlib

/-! Source: https://mathoverflow.net/questions/453452 -/

namespace OMA.S_mo_453452

open Filter

noncomputable def countValue {p : ℕ} (f : PowerSeries (ZMod p)) (a : ZMod p) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, if f.coeff i = a then 1 else 0

def Equidistributed {p : ℕ} (f : PowerSeries (ZMod p)) : Prop :=
  ∀ a, Tendsto (fun N : ℕ => countValue f a N / N) atTop (nhds (1 / (p : ℝ)))

/-- A sufficient condition is that the second series equals the
(p−1)-st power of the first times 1 + X + ⋯ + X^(p−1). -/
theorem main : ∀ (p : ℕ), p.Prime → ∀ f g : PowerSeries (ZMod p),
    Equidistributed f → Equidistributed g →
    g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ (p - 1) →
    Equidistributed (f * g) := by sorry

end OMA.S_mo_453452
