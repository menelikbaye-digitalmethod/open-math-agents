import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Real.Basic

/-!
First question of https://mathoverflow.net/questions/74165.
Let an irreducible real polynomial in three variables vanish on several circles
through p. All but one circle lie on a sphere and share another point b.
Must all first partial derivatives of the polynomial vanish at p?

The circles are positive-radius spheres intersected with planes through their
centres. The exceptional circle is required to have a point outside the common
sphere. The two distinct circles in the hypotheses express the plural circles
on that sphere.

Formalization by @s66lem.
-/

namespace OMA.S_mo_74165

open MvPolynomial

abbrev Point := Fin 3 → ℝ

abbrev Sphere (center : Point) (radius : ℝ) : Set Point :=
  {x | ∑ i, (x i - center i) ^ 2 = radius ^ 2}

abbrev Circle (center : Point) (radius : ℝ) (normal : Point) : Set Point :=
  {x | x ∈ Sphere center radius ∧ ∑ i, normal i * (x i - center i) = 0}

abbrev IsCircle (s : Set Point) : Prop :=
  ∃ (center : Point) (radius : ℝ) (normal : Point),
    0 < radius ∧ normal ≠ 0 ∧ s = Circle center radius normal

theorem main : ∀ (f : MvPolynomial (Fin 3) ℝ), Irreducible f →
    ∀ (p b center : Point) (radius : ℝ) (circles : Set (Set Point)) (exception : Set Point),
      b ≠ p → 0 < radius → exception ∈ circles →
      (circles \ {exception}).Nontrivial →
      (∀ c ∈ circles, IsCircle c ∧ p ∈ c ∧ ∀ x ∈ c, eval x f = 0) →
      (∀ c ∈ circles \ {exception}, b ∈ c ∧ c ⊆ Sphere center radius) →
      ¬ exception ⊆ Sphere center radius →
      ∀ i, eval p (pderiv i f) = 0 := by
  sorry

end OMA.S_mo_74165
