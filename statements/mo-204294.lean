import Mathlib
import Mathlib.Computability.TuringMachine.Computable

/-!
# Is Hankelability NP-hard?
Source: https://mathoverflow.net/questions/204294

We ask for a polynomial-time many-one reduction from Boolean CNF satisfiability.
The source is a language of words in a fixed alphabet of five tokens. Variables
have binary-string names. Signs (0,1), name digits (2,3) and an end-of-clause
token (4) make parsing unambiguous. Every clause, including an empty one,
has its own terminator. Malformed strings are no-instances.

The target consists of square Boolean matrices. Its encoding contains every
entry in row-major order. The side length is determined by the output length.
The actual running time of a deterministic finite-stack Turing machine is
bounded by a polynomial in the input word length (Mathlib TM2); work alphabets
are explicitly required to be finite.
-/

namespace OMA.S_mo_204294

abbrev Token := Fin 5
abbrev Name := List Bool
abbrev Literal := Bool × Name
abbrev Formula := List (List Literal)

def encodeLiteral (x : Literal) : List Token :=
  (if x.1 then 1 else 0) :: x.2.map (fun b => if b then 3 else 2)

def encodeFormula (F : Formula) : List Token :=
  F.flatMap (fun clause => clause.flatMap encodeLiteral ++ [4])

def satisfiable (F : Formula) : Prop :=
  ∃ assignment : Name → Bool,
    ∀ clause ∈ F, ∃ lit ∈ clause, assignment lit.2 = lit.1

def satWord (word : List Token) : Prop :=
  ∃ F : Formula, encodeFormula F = word ∧ satisfiable F

structure Instance where
  n : ℕ
  matrix : Matrix (Fin n) (Fin n) Bool

def encodeMatrix (A : Instance) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => A.matrix i j))).flatten

def hankelable (A : Instance) : Prop :=
  ∃ row col : Equiv.Perm (Fin A.n), ∀ i j k l : Fin A.n,
    i.val + j.val = k.val + l.val →
    A.matrix (row i) (col j) = A.matrix (row k) (col l)

/-- A polynomial-time Karp reduction from the NP-complete CNF-SAT language. -/
theorem main : ∃ reduce : List Token → Instance,
    (∃ machine : Turing.TM2ComputableInPolyTime (fun word : List Token => word)
        encodeMatrix reduce, ∀ stack, Finite (machine.tm.Γ stack)) ∧
    ∀ word, satWord word ↔ hankelable (reduce word) := by
  sorry

end OMA.S_mo_204294
