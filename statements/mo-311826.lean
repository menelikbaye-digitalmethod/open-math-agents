import Mathlib

namespace OMA.S_mo_311826

/-- https://mathoverflow.net/questions/311826
For a finite group with trivial integer coefficients, every 1-cocycle is
zero. In particular, the first-cohomology hypothesis holds for any pair of
finite groups. This does not assert that their higher cohomology rings agree.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G] (f : G → ℤ),
    (∀ g h, f (g * h) = f g + f h) → ∀ g, f g = 0 := by
  sorry

end OMA.S_mo_311826