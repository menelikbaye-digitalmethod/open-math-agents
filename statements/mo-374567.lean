import Mathlib

/-!
# MathOverflow 374567

Source: https://mathoverflow.net/questions/374567

The question asks how to compute the scalar part of an ordered product
of vectors in a real Euclidean Clifford algebra, including its sign.
Here the Euclidean quadratic form is negated to match the convention
that each unit vector squares to minus one.

The scalar projection is the change of quadratic form to zero, followed
by the exterior algebra augmentation. This sends the empty word to one
and every nonempty word of distinct orthonormal basis vectors to zero:
the contractions in the change of form vanish on those words.

The formula is the Pfaffian of the skew matrix whose upper triangular
entries are negative dot products of the input vectors. The Pfaffian
is defined by its first-row expansion, with value zero in odd size.
It can be evaluated by standard skew-symmetric Gaussian elimination.

MathOverflow status: the posted answer gave the magnitude via rotations, and a comment proposed a signed matching formula.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_374567

open CliffordAlgebra
open scoped BigOperators

abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The Euclidean dot product in coordinates. -/
noncomputable def euclidDot (d : ℕ) : LinearMap.BilinForm ℝ (Coordinates d) :=
  ∑ i : Fin d, (LinearMap.proj i).smulRight (LinearMap.proj i)

/-- The sign convention is that a unit vector squares to minus one. -/
noncomputable def cliffForm (d : ℕ) : QuadraticForm ℝ (Coordinates d) :=
  -((euclidDot d).toQuadraticMap)

noncomputable def exteriorAugment (d : ℕ) :
    CliffordAlgebra (0 : QuadraticForm ℝ (Coordinates d)) →ₐ[ℝ] ℝ :=
  CliffordAlgebra.lift 0 ⟨0, by simp⟩

/-- The scalar coefficient in the Clifford algebra. -/
noncomputable def scalarPart (d : ℕ) : CliffordAlgebra (cliffForm d) →ₗ[ℝ] ℝ :=
  (exteriorAugment d).toLinearMap.comp
    (CliffordAlgebra.changeForm (B := euclidDot d) (Q' := 0) (by simp [cliffForm]))

/-- Ordered product of the vectors in the Clifford algebra. -/
noncomputable def cliffWord (d : ℕ) {k : ℕ} (v : Fin k → Coordinates d) :
    CliffordAlgebra (cliffForm d) :=
  (List.ofFn fun i => ι (cliffForm d) (v i)).prod

/-- Negative dot products above the diagonal and their negatives below it. -/
noncomputable def skewGram (d : ℕ) {k : ℕ} (v : Fin k → Coordinates d) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if i < j then -euclidDot d (v i) (v j)
    else if j < i then euclidDot d (v j) (v i) else 0

/-- The first-row definition of the Pfaffian, extended by zero in odd size. -/
noncomputable def signedPfaffian : (k : ℕ) → Matrix (Fin k) (Fin k) ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A => ∑ j : Fin (n + 1),
      (-1 : ℝ) ^ j.val * A 0 j.succ *
        signedPfaffian n (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))

theorem main : ∀ (d k : ℕ) (v : Fin k → Coordinates d),
    scalarPart d (cliffWord d v) = signedPfaffian k (skewGram d v) := by
  sorry

end OMA.S_mo_374567
