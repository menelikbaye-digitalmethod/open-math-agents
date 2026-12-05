import Mathlib

/-!
# A boundary case for the stated matrix-order bound

The question quotes a lower bound under the conditions det A = 1 and
trace A ≥ 2. Taken literally, those conditions allow the 2×2 identity
matrix, whose order modulo every n is 1. We formalize these three facts;
they show that the quoted bound needs an additional hypothesis or a
strict trace inequality.

Source: https://mathoverflow.net/questions/269498
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_269498

theorem main : (1 : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 ∧
    (∀ n : ℕ, orderOf (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) = 1) := by sorry

end OMA.S_mo_269498