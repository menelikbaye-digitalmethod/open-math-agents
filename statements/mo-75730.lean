import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smallest ellipsoid enclosing an intersection
The input quadratic forms may be singular, as allowed in the question.
The enclosing ellipsoid is positive definite and minimizes volume.
Source: https://mathoverflow.net/questions/75730
-/

namespace OMA.S_mo_75730

open Matrix

def quadratic (W : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x ⬝ᵥ (W *ᵥ x)

def ellipsoid (W : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {x | quadratic W (x - c) ≤ 1}

theorem main :
    ∀ (W V : Matrix (Fin 2) (Fin 2) ℝ) (c d : Fin 2 → ℝ),
    W.PosSemidef → V.PosSemidef → c ≠ d →
    (interior (ellipsoid W c)).Nonempty → (interior (ellipsoid V d)).Nonempty →
    (ellipsoid W c ∩ ellipsoid V d).Nonempty →
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ),
      A.PosDef ∧ ellipsoid W c ∩ ellipsoid V d ⊆ ellipsoid A z ∧
      ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
        B.PosDef → ellipsoid W c ∩ ellipsoid V d ⊆ ellipsoid B w →
        MeasureTheory.volume (ellipsoid A z) ≤ MeasureTheory.volume (ellipsoid B w) :=
  by sorry

end OMA.S_mo_75730
