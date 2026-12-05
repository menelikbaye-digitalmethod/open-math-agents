import Mathlib

namespace OMA.S_mo_292522

open scoped LinearAlgebra.Projectivization

/--
Title: Group completion of Chow varieties
Source: https://mathoverflow.net/questions/292522

For `X = Spec (𝔽₂)` and `r = 0`, the effective cycles are indexed by `ℕ`
and the cycles by `ℤ` (the integer coefficient of the only point). If a
quasi-projective parameter variety existed, a locally closed projective
embedding over `𝔽₂` would induce an injection of these cycles into the
`𝔽₂`-rational points of a finite-dimensional projective space. The statement
rules out this necessary condition, using the linear-algebraic model of those
projective points.
-/
theorem main : ¬ ∃ (n : ℕ) (f : ℤ → ℙ (ZMod 2) (Fin (n + 1) → ZMod 2)),
    Function.Injective f := by sorry

end OMA.S_mo_292522
