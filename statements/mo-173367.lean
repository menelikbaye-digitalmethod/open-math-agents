import Mathlib

namespace OMA.S_mo_173367

open MeasureTheory ENNReal

/-- MathOverflow 173367, "Is there any weighted sobolev embedding with non-decaying weight"
https://mathoverflow.net/questions/173367

Is there any weighted Sobolev embedding like
`(∫_{ℝ^d} (1+|x|)^s |u|^p dx)^{1/p} ≤ C ‖∇^a u‖_{L^q}` with `s > 0`, for some appropriate
`p, q`? We state the existence of such an embedding (dimension `d ≥ 1`, exponents `p ≥ 1`,
`q ≥ 1`, derivative order `a`, a constant `C`, for all smooth compactly supported `u`, with
`∇^a u` the `a`-th iterated Fréchet derivative). -/
theorem main : ∃ (d : ℕ) (s p : ℝ) (q : ℝ≥0∞) (a : ℕ) (C : ℝ), 1 ≤ d ∧ 0 < s ∧ 1 ≤ p ∧ 1 ≤ q ∧
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      (∫ x, (1 + ‖x‖) ^ s * |u x| ^ p) ^ (1 / p) ≤
        C * (eLpNorm (fun x => ‖iteratedFDeriv ℝ a u x‖) q volume).toReal := by
  sorry

end OMA.S_mo_173367
