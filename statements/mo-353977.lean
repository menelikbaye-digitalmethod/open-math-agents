import Mathlib

/-!
# Reverse spectral bounds for the imaginary part of a complex symmetric matrix

Source: https://mathoverflow.net/questions/353977

The reverse-bound question is phrased as whether the spectrum of A + iB,
including multiplicities, can give a finite lower bound on the least
eigenvalue of B or a finite upper bound on its greatest eigenvalue.
-/

namespace OMA.S_mo_353977

theorem main :
    ∀ lower upper : ℕ → Polynomial ℂ → ℝ,
      ∃ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
        A.IsSymm ∧ B.IsSymm ∧
        let p := (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).charpoly
        (∀ z : ℂ, p.IsRoot z → 0 < z.im) ∧
        (∃ x : ℝ, B.charpoly.IsRoot x ∧ x < lower n p) ∧
        (∃ y : ℝ, B.charpoly.IsRoot y ∧ upper n p < y) := by sorry

end OMA.S_mo_353977
