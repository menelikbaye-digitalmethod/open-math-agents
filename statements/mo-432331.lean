import Mathlib

open Matrix

namespace OMA.S_mo_432331

abbrev ZMat := Matrix (Fin 2) (Fin 2) ℤ

def mixedDet (B C : ZMat) : ℤ :=
  C 0 0 * B 1 1 + B 0 0 * C 1 1 - C 0 1 * B 1 0 - B 0 1 * C 1 0

-- Source https://mathoverflow.net/questions/432331.
-- The right side says that the gcd of the four entries divides twice m.
theorem main :
    ∀ (A : ZMat) (m n : ℤ), 0 < m → 0 < n → m + n = A.det →
      ((∃ B C : ZMat, B + C = A ∧ B.det = m ∧ C.det = n ∧ mixedDet B C = 0) ↔
        (∀ d : ℤ, (∀ i j, d ∣ A i j) → d ∣ 2 * m)) := by sorry

end OMA.S_mo_432331
