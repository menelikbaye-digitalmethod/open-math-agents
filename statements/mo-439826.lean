import Mathlib

namespace OMA.S_mo_439826

/-- In the hyperbolic lattice `U⊕U`, the rank-two sublattice
`(a,2a,b,−2b)` is primitive and has quadratic values divisible by 4, hence
contains no vector of square −2. This is a concrete low-rank example related
to MathOverflow 439826; its embedding into the K3 lattice and the sharp
high-rank question are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ v : Fin 4 → ℤ, v 1 = 2*v 0 → v 3 = -2*v 2 →
      2*(v 0*v 1+v 2*v 3) ≠ -2) ∧
    (∀ (m : ℤ), m ≠ 0 → ∀ v : Fin 4 → ℤ,
      m*v 1 = 2*(m*v 0) → m*v 3 = -2*(m*v 2) →
      v 1 = 2*v 0 ∧ v 3 = -2*v 2) := by
  sorry

end OMA.S_mo_439826