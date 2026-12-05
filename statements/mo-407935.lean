import Mathlib

/-!
# MathOverflow 407935

Source: https://mathoverflow.net/questions/407935

Over an algebraically closed field of characteristic zero, every smooth
projective morphism to `ℙ¹` admits a section (by symplectic methods).
The question asks whether the same holds in positive characteristic.
A proposed counterexample was posted and then withdrawn, and the
comments do not settle the matter.

Here a morphism `f : X → ℙ¹` is treated as a smooth projective
morphism from a projective variety when `X` admits a closed immersion
into some `ℙ^N` and `f` is smooth and proper.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace OMA.S_mo_407935

/-- The standard `ℕ`-grading on the coordinate ring `k[x₀,…,x_r]`. -/
noncomputable instance coordRing.gradedAlgebra (k : Type) [CommRing k] (r : ℕ) :
    GradedAlgebra (homogeneousSubmodule (Fin (r + 1)) k) :=
  MvPolynomial.gradedAlgebra

/-- Projective `r`-space over `k`. -/
noncomputable def projectiveSpace (k : Type) [CommRing k] (r : ℕ) : Scheme :=
  Proj (homogeneousSubmodule (Fin (r + 1)) k)

/-- A scheme is a closed subscheme of some projective space over `k`. -/
def IsProjectiveVarietyOver (k : Type) [CommRing k] (X : Scheme) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projectiveSpace k N), IsClosedImmersion i

/-- Over an algebraically closed field of positive characteristic, does
every smooth proper morphism from a projective variety to `ℙ¹` admit a
section? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Scheme)
      (f : X ⟶ projectiveSpace k 1),
      ringChar k ≠ 0 →
        IsProjectiveVarietyOver k X →
          Smooth f →
            IsProper f →
              ∃ (s : projectiveSpace k 1 ⟶ X), s ≫ f = 𝟙 (projectiveSpace k 1) := by
  sorry

end OMA.S_mo_407935
