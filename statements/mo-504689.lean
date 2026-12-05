import Mathlib

/-!
# Irrational elements of a C*-algebra

Source: https://mathoverflow.net/questions/504689
Credit: @CydeWeys

MathOverflow #504689 defines an irrational element of a unital `C*`-algebra `A` to be an
element `θ ∈ A` whose spectrum has empty intersection with `ℚ ⊂ ℝ ⊂ ℂ`, and asks whether
the set of irrational elements is connected.

The answer is negative for general unital `C*`-algebras (even commutative ones, such as
`C(Circle, ℂ)`, where winding numbers separate connected components), and affirmative for
`M₂(ℂ) = Matrix (Fin 2) (Fin 2) ℂ` (explicitly highlighted in the question).

Formalization choices:
* `irrationalElements A` is `{θ : A | ∀ q : ℚ, (q : ℂ) ∉ spectrum ℂ θ}`.
* Unital `C*`-algebras over `ℂ` are typed via `NormedRing`, `CompleteSpace`, `NormedAlgebra ℂ`,
  `StarRing`, and `CStarRing`.
* `theorem main` establishes both that there exists a unital `C*`-algebra whose set of
  irrational elements is disconnected, and that `irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)`
  is connected.
-/

namespace OMA.S_mo_504689

noncomputable section

/-- The set of irrational elements of a `ℂ`-algebra: elements whose spectrum avoids `ℚ`. -/
def irrationalElements (A : Type*) [Ring A] [Algebra ℂ A] : Set A :=
  {θ : A | ∀ q : ℚ, (q : ℂ) ∉ spectrum ℂ θ}

/-- For general unital `C*`-algebras the set of irrational elements need not be connected,
whereas for `M₂(ℂ)` it is connected. -/
theorem main :
    (∃ (A : Type) (_ : NormedRing A) (_ : CompleteSpace A)
        (_ : NormedAlgebra ℂ A) (_ : StarRing A) (_ : CStarRing A),
        ¬ IsConnected (irrationalElements A)) ∧
    IsConnected (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)) := by
  sorry

end

end OMA.S_mo_504689
