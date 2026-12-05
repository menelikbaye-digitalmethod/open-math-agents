import Mathlib
/-!
# A local obstruction for a fixed vector potential
Take v(x,y,z)=(0,0,1+x²); then curl v=(0,−2x,0). The potential is
nonzero where its curl vanishes. Moreover, for any proposed constant K,
a sufficiently thin region around x=0 has |v|>K|curl v| pointwise.
This exhibits the gauge obstruction to a uniform local estimate for an
arbitrarily chosen potential; it does not address other gauge choices.
Source: https://mathoverflow.net/questions/456270
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_456270

theorem main : (∀ x : ℝ, HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x) ∧
  ∀ K : ℝ, 0 ≤ K → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, |x| < δ → K*|-2*x| < |1+x^2| := by sorry
end OMA.S_mo_456270