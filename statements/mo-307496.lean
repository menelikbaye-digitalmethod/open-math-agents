import Mathlib

/-!
# Algebraic maps between two limit cycles of a polynomial Liénard system

Source: https://mathoverflow.net/questions/307496
Credit: @matteson

This is the affirmative existence question in the source: a single real
polynomial F must have two distinct limit cycles, and one polynomial or rational
map must send the first cycle onto the second as a set. The map need not
conjugate flows, preserve their time parametrizations, or be invertible.

A limit cycle means an isolated nonconstant periodic orbit. Isolation is among
all nonconstant periodic orbits, not just among attracting or hyperbolic ones.
No hyperbolicity, stability, degree bound, symmetry, or nesting condition is
added. The polynomial vector field is exactly (y-F(x),-x).

The source writes g : ℝ² → ℝ². Accordingly, a rational map is read here as a
map defined on the entire real plane: each component has a polynomial quotient
representation with denominator nowhere zero on ℝ². This domain convention is
explicit; a rational expression with a pole on the real plane is not silently
totalized by Lean's division-by-zero convention. Polynomial maps are also
listed separately, exactly as in the question (and are covered by denominator 1).
The source's opening observation about the Van der Pol system is motivation,
not the requested example, and is not a hypothesis of `main`.
-/

namespace OMA.S_mo_307496

abbrev Plane := Fin 2 → ℝ

noncomputable def vectorField (F : Polynomial ℝ) (z : Plane) : Plane :=
  ![z 1 - F.eval (z 0), -z 0]

/-- The image of a nonconstant periodic solution, with a strictly positive period. -/
def IsPeriodicOrbit (F : Polynomial ℝ) (Γ : Set Plane) : Prop :=
  ∃ (u : ℝ → Plane) (T : ℝ), 0 < T ∧ Function.Periodic u T ∧
    (∃ s t : ℝ, u s ≠ u t) ∧
    (∀ t : ℝ, HasDerivAt u (vectorField F (u t)) t) ∧
    Set.range u = Γ

/-- An isolated periodic orbit; equilibria and periodic annuli are excluded. -/
def IsLimitCycle (F : Polynomial ℝ) (Γ : Set Plane) : Prop :=
  IsPeriodicOrbit F Γ ∧
    ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
      ∀ Γ' : Set Plane, IsPeriodicOrbit F Γ' → Γ' ⊆ U → Γ' = Γ

def IsPolynomialMap (g : Plane → Plane) : Prop :=
  ∃ p : Fin 2 → MvPolynomial (Fin 2) ℝ,
    ∀ z : Plane, ∀ i : Fin 2, g z i = MvPolynomial.eval z (p i)

/-- A rational map defined everywhere on the real plane, without real poles. -/
def IsRationalMap (g : Plane → Plane) : Prop :=
  ∃ p q : Fin 2 → MvPolynomial (Fin 2) ℝ,
    (∀ z : Plane, ∀ i : Fin 2, MvPolynomial.eval z (q i) ≠ 0) ∧
    ∀ z : Plane, ∀ i : Fin 2,
      g z i = MvPolynomial.eval z (p i) / MvPolynomial.eval z (q i)

theorem main :
    ∃ (F : Polynomial ℝ) (Γ₁ Γ₂ : Set Plane) (g : Plane → Plane),
      IsLimitCycle F Γ₁ ∧ IsLimitCycle F Γ₂ ∧ Γ₁ ≠ Γ₂ ∧
      (IsPolynomialMap g ∨ IsRationalMap g) ∧ g '' Γ₁ = Γ₂ := by
  sorry

end OMA.S_mo_307496
