import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Intersections of strict transform and strict transform of intersections

Source: https://mathoverflow.net/questions/384758
Credit: @yhay81

The question asks when the intersection of the strict transforms of `Z₁` and `Z₂` in a blowup
`Bl_Y X` is the strict transform of `Z₁ ∩ Z₂`. It notes that the answer is no in general, and
that even when `Y` is a Cartier divisor one does not always have
`cl(Z₁ - Y) ∩ cl(Z₂ - Y) = cl(Z₁ ∩ Z₂ - Y)` in `X`, with the example `X = 𝔸²`,
`Y = {y = 0}`, `Z₁ = {x = 0}`, `Z₂ = {x = y}`.

That example is formalized here over `ℂ`, with `cl` the Zariski closure in `𝔸²(ℂ) = ℂ²`: the
set of points where every polynomial vanishing on the given set vanishes. The origin lies in
`cl(Z₁ - Y) ∩ cl(Z₂ - Y)`, while `Z₁ ∩ Z₂ - Y` is empty, so the two sides differ.

Not stated here: the second example (blowing up the origin with tangent curves) and the
question itself (conditions under which the equality holds).
-/

namespace OMA.S_mo_384758

/-- The Zariski closure of `S ⊆ ℂ²`: the common zeros of all polynomials vanishing on `S`. -/
def zcl (S : Set (Fin 2 → ℂ)) : Set (Fin 2 → ℂ) :=
  {p | ∀ f : MvPolynomial (Fin 2) ℂ, (∀ s ∈ S, MvPolynomial.eval s f = 0) →
    MvPolynomial.eval p f = 0}

/-- `Y = {y = 0}`. -/
def Y : Set (Fin 2 → ℂ) := {p | p 1 = 0}

/-- `Z₁ = {x = 0}`. -/
def Z₁ : Set (Fin 2 → ℂ) := {p | p 0 = 0}

/-- `Z₂ = {x = y}`. -/
def Z₂ : Set (Fin 2 → ℂ) := {p | p 0 = p 1}

/-- `cl(Z₁ - Y) ∩ cl(Z₂ - Y) ≠ cl(Z₁ ∩ Z₂ - Y)`. -/
theorem main : zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) ≠ zcl ((Z₁ ∩ Z₂) \ Y) := by
  sorry

end OMA.S_mo_384758
