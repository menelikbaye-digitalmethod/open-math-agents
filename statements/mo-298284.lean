import Mathlib

namespace OMA.S_mo_298284

/-- Source: https://mathoverflow.net/questions/298284
If a spectral zeta function transforms under metric scaling as ζ_c(s)=c^s ζ(s),
then ζ_c'(0)=ζ'(0)+log(c)ζ(0). When c≠1 and ζ(0)≠0 the derivative changes,
which is an obstruction to a scale-invariant formula for ζ'(0). The spectral
scaling law, curvature integral, and value ζ(0) are not formalized here. -/
theorem main : ∀ (c : ℝ) (f : ℝ → ℝ) (d : ℝ), 0 < c →
    HasDerivAt f d 0 →
    HasDerivAt (fun s => f s * c^s) (d + f 0 * Real.log c) 0 ∧
    (c ≠ 1 → f 0 ≠ 0 → d + f 0 * Real.log c ≠ d) := by
  sorry

end OMA.S_mo_298284