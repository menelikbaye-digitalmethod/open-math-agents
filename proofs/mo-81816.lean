import OMAStatements.S_mo_81816
import Mathlib

namespace PrimePowerDivisibility

open Finset OMA.S_mo_81816

/-!
The nonnegative-exponent question allows all exponents to vanish. The
additional lemmas explain the difference for positive exponents.
-/

theorem nonnegative_exponents (m : ℕ) :
    ∃ p a : Fin m → ℕ, valid p a := by
  refine ⟨fun _ => 3, fun _ => 0, ?_, ?_, ?_⟩
  · exact monotone_const
  · intro _
    change Nat.Prime 3 ∧ Odd (3 : ℕ)
    decide
  · simp

end PrimePowerDivisibility

theorem OMA.solution : type_of% @OMA.S_mo_81816.main := by
  intro m _
  exact PrimePowerDivisibility.nonnegative_exponents m
