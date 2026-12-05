import Mathlib

/-!
# Deterministic isolation of a satisfying assignment

Source: https://mathoverflow.net/questions/407498 (retg, 2021, CC BY-SA).
Credit: @mariebks

The question asks for one deterministic polynomial-time transformation that succeeds on every
input. We state its affirmative answer. Both its input and its output are CNF formulas in the
standard DIMACS representation. Assignments are counted on the variables occurring in the output.
-/

namespace OMA.S_mo_407498

open Std.Sat

/-- The finite-alphabet word on which the running time is measured. -/
def encodeCNF (F : CNF ℕ) : List UInt8 :=
  F.dimacs.toUTF8.data.toList

/-- There is a satisfying assignment, and any two satisfying assignments agree on every
variable of the formula. Natural numbers outside its finite support do not name variables
of this SAT instance. -/
def uniquelySatisfiable (F : CNF ℕ) : Prop :=
  ∃ a : ℕ → Bool, F.Sat a ∧
    ∀ b : ℕ → Bool, F.Sat b → ∀ v : ℕ, F.VarMem v → a v = b v

/-- Can SAT be reduced in deterministic polynomial time to formulas with zero or one
satisfying assignment while preserving satisfiability? -/
theorem main :
    ∃ f : CNF ℕ → CNF ℕ,
      (∃ machine : Turing.TM2ComputableInPolyTime encodeCNF encodeCNF f,
        ∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ F, (F.Unsat → (f F).Unsat) ∧
        ((∃ a : ℕ → Bool, F.Sat a) → uniquelySatisfiable (f F)) := by
  sorry

end OMA.S_mo_407498
