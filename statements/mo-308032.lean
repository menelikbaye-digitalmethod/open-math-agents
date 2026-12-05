import Mathlib

/-!
# The law of quadratic reciprocity

The question starts from a consequence of quadratic reciprocity, `∏_p (a, -1)_{ℚ_p} = sgn(a)`, and asks
whether it generalizes. Formalized here: the reciprocity law itself: for distinct odd primes `p`, `q`,
`(p/q)(q/p) = (-1)^((p-1)/2 · (q-1)/2)`.

Source: https://mathoverflow.net/questions/308032
-/

namespace OMA.S_mo_308032

theorem main : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 → p ≠ q →
    legendreSym q (p : ℤ) * legendreSym p (q : ℤ) = (-1) ^ (p / 2 * (q / 2)) := by
  sorry

end OMA.S_mo_308032
