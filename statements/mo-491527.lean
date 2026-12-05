import Mathlib

/-!
An equation involving square or cube roots of real polynomials has an
equivalent system of polynomial equations with auxiliary variables. Square
roots have nonnegative values, encoded by another square, and the variables
for reciprocal denominators exclude zeros. In general, there need not be
any nonzero polynomial in the original variables vanishing at every
solution. This can already fail for one square root and one real variable.

Source: https://mathoverflow.net/questions/491527
-/

namespace OMA.S_mo_491527

open scoped BigOperators

def IsRadical (cube : Bool) (a r : ℝ) : Prop :=
  if cube then r ^ 3 = a else 0 ≤ r ∧ r ^ 2 = a

theorem main :
    (∀ (n : ℕ) (cube : Fin n → Bool)
      (f g h : Fin n → MvPolynomial (Fin n) ℝ) (φ : MvPolynomial (Fin n) ℝ)
      (x : Fin n → ℝ),
      (∃ r : Fin n → ℝ,
        (∀ i, IsRadical (cube i) ((h i).eval x) (r i) ∧ (g i).eval x * r i ≠ 0) ∧
        ∑ i, (f i).eval x / ((g i).eval x * r i) = φ.eval x) ↔
      (∃ r v z : Fin n → ℝ,
        (∀ i, if cube i then r i ^ 3 = (h i).eval x
          else r i ^ 2 = (h i).eval x ∧ r i = z i ^ 2) ∧
        (∀ i, (g i).eval x * r i * v i = 1) ∧
        ∑ i, (f i).eval x * v i = φ.eval x)) ∧
    (∃ f g h φ : Polynomial ℝ,
      (∃ x : ℝ, 0 < h.eval x ∧ g.eval x ≠ 0 ∧
        f.eval x / (g.eval x * Real.sqrt (h.eval x)) ≠ φ.eval x) ∧
      ∀ P : Polynomial ℝ,
        (∀ x : ℝ, 0 < h.eval x → g.eval x ≠ 0 →
          f.eval x / (g.eval x * Real.sqrt (h.eval x)) = φ.eval x → P.eval x = 0) →
        P = 0) := by sorry

end OMA.S_mo_491527
