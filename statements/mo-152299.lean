import Mathlib

/-!
# The functional equation of the Gamma function

The question asks for a recurrence for the digamma function `ψ(x + p/q)`, by analogy with
`ψ(x + N) = ψ(x) + ∑_{k < N} 1/(x + k)`, which comes from `Γ(s + 1) = s·Γ(s)`. Formalized here: that
functional equation for real `s ≠ 0`.

Source: https://mathoverflow.net/questions/152299
-/

namespace OMA.S_mo_152299

theorem main : ∀ s : ℝ, s ≠ 0 → Real.Gamma (s + 1) = s * Real.Gamma s := by
  sorry

end OMA.S_mo_152299
