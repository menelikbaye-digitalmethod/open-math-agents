import Mathlib

/-!
The question asks for an upper bound on an exponential sum that mixes an additive character of 𝔽_q
with powers of a primitive element. The classical evaluation such bounds start from is stated here:
for a nontrivial multiplicative character χ and a primitive additive character ψ of a finite field
F, g(χ, ψ) · g(χ⁻¹, ψ⁻¹) = |F|; for complex characters this gives |g(χ, ψ)| = √|F|.

Source: https://mathoverflow.net/questions/357098
-/

namespace OMA.S_mo_357098

/-- The product formula for Gauss sums. -/
theorem main : ∀ (F : Type) [Field F] [Fintype F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ),
    χ ≠ 1 → ψ.IsPrimitive → gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card F := by
  sorry

end OMA.S_mo_357098
