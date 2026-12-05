import Mathlib

namespace OMA.S_mo_492299

/-- MathOverflow 492299, the equality question. In a nonunital algebra the
spectrum is taken in the unitization, as given by quasispectrum. -/
theorem main :
    (∀ (A : Type) [CStarAlgebra A] (x : A),
      ∃ y : A, IsStarNormal y ∧ spectrum ℂ y = spectrum ℂ x) ∧
    (∀ (A : Type) [NonUnitalCStarAlgebra A] (x : A),
      ∃ y : A, IsStarNormal y ∧ quasispectrum ℂ y = quasispectrum ℂ x) := by
  sorry

end OMA.S_mo_492299
