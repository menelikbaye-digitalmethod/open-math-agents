import Mathlib

/-!
# How much choice is required for a countably-infinite index subgroup of the real additive group?

Source: https://mathoverflow.net/questions/345034
Credit: @yhay81

The question considers subgroups of the additive group of real numbers with countably infinite
index. It explains that with the axiom of choice such a subgroup exists: take a Hamel basis `B`
of `ℝ` over `ℚ`, use it to build a surjective homomorphism `F : ℝ → ℚ`, and take the kernel of
`F`, whose cosets are the fibres `F⁻¹(q)`, `q ∈ ℚ`. It then asks how much choice the existence of
such a subgroup needs over `ZF`.

Stated here: the existence claim, in Lean's classical foundations (which include choice). The
index is countably infinite when the quotient `ℝ ⧸ H` is countable and infinite.

Not stated here: the remark that such a subgroup yields a non-Lebesgue-measurable set, and the
questions about its strength relative to Hamel bases and other choice principles over `ZF`.
-/

namespace OMA.S_mo_345034

/-- The additive group `ℝ` has a subgroup of countably infinite index. -/
theorem main : ∃ H : AddSubgroup ℝ, Countable (ℝ ⧸ H) ∧ Infinite (ℝ ⧸ H) := by
  sorry

end OMA.S_mo_345034
