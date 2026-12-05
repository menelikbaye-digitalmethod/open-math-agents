import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# OEIS A138004 — uniform nontrivial binary Ducci cycle lengths

The OEIS entry conjectures that every term is prime. Its cross-reference to
A111944 describes membership by the occurrence of exactly two lengths,
including the zero fixed point. Thus a nontrivial cycle must occur.
At width one every tuple maps to zero, in agreement with the listed terms.

Sources: https://oeis.org/A138004 and https://oeis.org/A111944
-/

namespace OMA.S_oeis_a138004

/-- Replace each bit by its sum modulo two with the next bit in cyclic order. -/
def ducci {k : ℕ} (x : Fin k → ZMod 2) (i : Fin k) : ZMod 2 :=
  x i + x (finRotate k i)

/-- The least positive return times of periodic configurations other than zero. -/
def nontrivialCycleLengths (k : ℕ) : Set ℕ :=
  {m | ∃ x : Fin k → ZMod 2, x ≠ 0 ∧ x ∈ Function.periodicPts ducci ∧
    Function.minimalPeriod ducci x = m}

/-- Every odd width with a single occurring nontrivial cycle length is prime. -/
theorem main : ∀ k : ℕ, Odd k → (∃ m : ℕ, nontrivialCycleLengths k = {m}) →
    Nat.Prime k := by
  sorry

end OMA.S_oeis_a138004
