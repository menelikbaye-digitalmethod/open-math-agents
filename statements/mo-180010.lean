import Mathlib

/-!
# Jacobian rank on the complex torus

https://mathoverflow.net/questions/180010

Question 2 in the original post asks for a point of the nonempty torus part of
an affine variety at which the Jacobian of an ideal defining the variety
set-theoretically detects its dimension. The ideal may be nonradical.
The dimension of this open subvariety is the Krull dimension of its
Zariski closure, computed via its vanishing ideal.
-/

namespace OMA.S_mo_180010

open MvPolynomial

def torusPart {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {p ∈ zeroLocus ℂ I | ∀ j, p j ≠ 0}

noncomputable def jacobian {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) ℂ)
    (p : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => aeval p (pderiv j (f i))

theorem main : ∀ (m n : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ)
    (I : Ideal (MvPolynomial (Fin n) ℂ)), Ideal.span (Set.range f) = I →
    (I.radical).IsPrime → (torusPart I).Nonempty →
    ∃ p ∈ torusPart I,
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ (torusPart I)) =
        ((n - (jacobian f p).rank : ℕ) : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_180010
