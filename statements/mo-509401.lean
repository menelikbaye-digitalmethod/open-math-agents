import Mathlib

/-! Source: https://mathoverflow.net/questions/509401 -/

namespace OMA.S_mo_509401

/-- Inverse powers with a unit shift give an infinite family of generating
functions. Each order of derivative whose exponent exceeds one gives an
integer multiple of a Riemann zeta value. -/
theorem main : ∀ s k : ℕ, 1 < s + k →
    let f : ℂ → ℂ := fun z => (z + 1) ^ (-(s : ℤ))
    (∑' n : ℕ, iteratedDeriv k f (n : ℂ)) =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * riemannZeta (s + k : ℕ) := by sorry

end OMA.S_mo_509401
