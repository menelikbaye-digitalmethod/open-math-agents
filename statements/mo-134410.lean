import Mathlib

/-!
# A repeated singular value with no unit diagonal entry

Source: https://mathoverflow.net/questions/134410
Credit: @marcusbuffett

In dimension four both questions have negative answers for every positive diagonal, including a generic one. For every parameter above the indicated threshold, zero is a repeated eigenvalue of the shifted Gram matrix in the question.
-/

namespace OMA.S_mo_134410

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
abbrev Four := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

def diagTwo (a b : ℝ) : Two := !![a, 0; 0, b]

def joinBlocks (M N : Two) : Four := Matrix.fromBlocks M 0 0 N

theorem main :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    ∀ t : ℝ, a + b + c + d < t →
    let A := joinBlocks (diagTwo a b) (diagTwo c d)
    ∃ U : Four, U * U.transpose = 1 ∧ (∀ i, |U i i| < 1) ∧
      Polynomial.X ^ 2 ∣ (A ^ 2 + t • (U * A + A * U.transpose)).charpoly := by sorry

end OMA.S_mo_134410
