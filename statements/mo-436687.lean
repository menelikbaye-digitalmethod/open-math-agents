import Mathlib

/-! Source: https://mathoverflow.net/questions/436687 -/

namespace OMA.S_mo_436687

open MvPolynomial

/-- The requested bounds, with the width allowed to vary up to a prescribed limit. -/
def HasFactorization {F : Type} [Field F] {n k : ℕ}
    (c : Matrix (Fin n) (Fin 1) (MvPolynomial (Fin k) F)) (width : ℕ) : Prop :=
  ∃ r ≤ width, ∃ (a : Matrix (Fin n) (Fin r) (MvPolynomial (Fin k) F))
    (b : Matrix (Fin r) (Fin 1) (MvPolynomial (Fin k) F)),
    a * b = c ∧ ∀ i j, (a i j).totalDegree ≤ 1

/-- The proposed simultaneous bounds of affine entries and at most k columns,
including the question's size and individual-degree restrictions. -/
theorem main :
    ∀ (F : Type) [Field F] (n k : ℕ), k < n →
      ∀ c : Matrix (Fin n) (Fin 1) (MvPolynomial (Fin k) F),
        (∀ i j, degreeOf j (c i 0) < n) → HasFactorization c k := by sorry

end OMA.S_mo_436687
