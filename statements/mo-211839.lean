import Mathlib

/-!
# A coordinate stratum in Gr(2,4)

For any nonzero a,b,c∈ℂ, there is a 2-plane in ℂ⁴ whose Plücker
coordinates p₁₂,p₁₃,p₁₄ vanish and p₂₃,p₂₄,p₃₄ are a,b,c. We construct
two independent spanning vectors and verify all six minors. This gives
an explicit family in the orbit intersection considered in the question;
we do not assert a codimension or irreducibility calculation.

Source: https://mathoverflow.net/questions/211839
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_211839

theorem main : ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ∃ u v : Fin 4 → ℂ,
      (∀ s t : ℂ, (∀ i, s*u i+t*v i = 0) → s=0 ∧ t=0) ∧
      u 0*v 1-u 1*v 0=0 ∧ u 0*v 2-u 2*v 0=0 ∧ u 0*v 3-u 3*v 0=0 ∧
      u 1*v 2-u 2*v 1=a ∧ u 1*v 3-u 3*v 1=b ∧ u 2*v 3-u 3*v 2=c := by sorry

end OMA.S_mo_211839