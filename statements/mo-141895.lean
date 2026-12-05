import Mathlib

/-!
# Elliptic curves and quasi-self-reciprocal polynomials

Source: https://mathoverflow.net/questions/141895
Credit: @harryxo

The question asks how to construct further instances of Kihara's
coefficient k(t) satisfying k(t) = k(m/t) t^12 / m^6, starting with a
different rational parameter m.

Formalization notes

* `coefficient` is the sextic expression in the source, with the factor
  1/4. Kihara's original polynomial is formed with his three displayed
  inputs. Polynomials over ℚ give rational-function witnesses.
* `IsNewExample` requires a polynomial of degree 12 with nonzero constant
  coefficient, different from the original. It tests the identity at
  every nonzero rational t, which is equivalent to the rational-function
  identity since ℚ is infinite. The hypothesis m ≠ 0 makes the inversion
  and its scale well-defined.
* The first part of `main` supplies a construction for any nonzero m.
  The second also answers the motivating six-point question for a
  parameter different from Kihara's. The coordinates are exactly ab, bc,
  ca followed by the same products after inversion and scaling.
  Six distinct values at one valid specialization imply that the six
  rational functions are distinct. The nonzero coefficient value at
  that specialization ensures the specialized cubic is nonsingular.
-/

namespace OMA.S_mo_141895

open Polynomial

noncomputable def coefficient {R : Type*} [CommRing R] (quarter a b c : R) : R :=
  quarter * (a ^ 6 + b ^ 6 + c ^ 6 -
    2 * a ^ 3 * b ^ 3 - 2 * b ^ 3 * c ^ 3 - 2 * c ^ 3 * a ^ 3)

noncomputable def curveCoefficient (a b c : ℚ[X]) : ℚ[X] :=
  coefficient (C (1 / 4)) a b c

noncomputable def kihara : ℚ[X] :=
  curveCoefficient (3 * X ^ 3 - 49) (3 * X ^ 3 + 16) 39

def IsNewExample (m : ℚ) (a b c : ℚ[X]) : Prop :=
  let k := curveCoefficient a b c
  k.natDegree = 12 ∧ k.coeff 0 ≠ 0 ∧ k ≠ kihara ∧
    ∀ t : ℚ, t ≠ 0 → k.eval t = k.eval (m / t) * t ^ 12 / m ^ 6

noncomputable def xCoordinates (m : ℚ) (a b c : ℚ[X]) (t : ℚ) : Fin 6 → ℚ :=
  let a₀ := a.eval t
  let b₀ := b.eval t
  let c₀ := c.eval t
  let a₁ := a.eval (m / t) * (t ^ 2 / m)
  let b₁ := b.eval (m / t) * (t ^ 2 / m)
  let c₁ := c.eval (m / t) * (t ^ 2 / m)
  ![a₀ * b₀, b₀ * c₀, c₀ * a₀, a₁ * b₁, b₁ * c₁, c₁ * a₁]

theorem main :
    (∀ m : ℚ, m ≠ 0 → ∃ a b c : ℚ[X], IsNewExample m a b c) ∧
    (∃ m : ℚ, m ≠ 0 ∧ m ≠ 14 / 3 ∧ ∃ a b c : ℚ[X], IsNewExample m a b c ∧
      (∀ t : ℚ, t ≠ 0 → ∀ i : Fin 6, ∃ y : ℚ,
        y ^ 2 = xCoordinates m a b c t i ^ 3 + (curveCoefficient a b c).eval t) ∧
      ∃ t : ℚ, t ≠ 0 ∧ (curveCoefficient a b c).eval t ≠ 0 ∧
        Function.Injective (xCoordinates m a b c t)) := by
  sorry

end OMA.S_mo_141895
