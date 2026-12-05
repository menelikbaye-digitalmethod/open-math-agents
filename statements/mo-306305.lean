import Mathlib

namespace OMA.S_mo_306305

/-- A reduced set of `s` distinct rational points in a projective plane
is `(s-1)`-normal. Nonzero homogeneous coordinate representatives
trivialize the fibers of the twisting sheaf at the points, so the
restriction map in these coordinates is evaluation of homogeneous
polynomials. -/
theorem main : ∀ (K : Type) [Field K] (s : ℕ) (p : Fin s → Fin 3 → K),
    (∀ i, p i ≠ 0) →
    (∀ i j, i ≠ j → ∀ a : K, p i ≠ a • p j) →
    ∀ v : Fin s → K, ∃ f : MvPolynomial (Fin 3) K,
      f.IsHomogeneous (s - 1) ∧ ∀ i, MvPolynomial.eval (p i) f = v i := by
  sorry

end OMA.S_mo_306305
