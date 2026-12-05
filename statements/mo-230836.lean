import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Exponential analogue of formal connections

Source: https://mathoverflow.net/questions/230836
Credit: @yhay81

The question starts from `F = ℂ((t))`, `G = GLₙ`, and the statement that `G(F)` acts on
`𝔤(F)` by gauge transformations

  `g.x := g x g⁻¹ + ġ g⁻¹`,

where `ġ` is the matrix obtained by differentiating the entries of `g` with respect to `t`.

Stated here is that this formula defines a group action (`1.x = x` and `(gh).x = g.(h.x)`).
It is stated for any commutative ring `R` with a derivation `D : R → R` (a `Derivation ℤ R R`;
`d/dt` on `ℂ((t))` is one), any `n`, invertible matrices `g, h ∈ GLₙ(R)` and any matrix
`x ∈ Mₙ(R)`, with `ġ` the entrywise derivative `g.map D`.

Not stated here: the extended loop algebra `𝔤(F) ⊕ ℂ∂`, its group, and the question about the
restricted adjoint action.
-/

namespace OMA.S_mo_230836

/-- The gauge transformation `g.x = g x g⁻¹ + ġ g⁻¹`, with `ġ` the entrywise derivative. -/
def act {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (g : GL (Fin n) R) (x : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (g : Matrix (Fin n) (Fin n) R) * x * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) +
    (g : Matrix (Fin n) (Fin n) R).map D * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)

theorem main :
    ∀ (R : Type) [CommRing R] (D : Derivation ℤ R R) (n : ℕ) (x : Matrix (Fin n) (Fin n) R),
      act D 1 x = x ∧ ∀ g h : GL (Fin n) R, act D (g * h) x = act D g (act D h x) := by
  sorry

end OMA.S_mo_230836
