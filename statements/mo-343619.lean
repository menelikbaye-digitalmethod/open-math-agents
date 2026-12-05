import Mathlib

/-!
# Is integer circuit membership undecidable?

Source: https://mathoverflow.net/questions/343619
Credit: @marcusbuffett
-/

namespace OMA.S_mo_343619

open scoped BigOperators

/-- A sparse integer polynomial, with a monomial represented by its
coefficient and the list of variable indices in its product. -/
abbrev SparsePolynomial := List (ℤ × List ℕ)

/-- A topologically ordered stack circuit. An instruction is an opcode
and its constant and variable operands. Opcodes 0 through 4 push a
constant, push a variable, add, subtract, and multiply, respectively. -/
abbrev Circuit := List (ℕ × (ℤ × ℕ))

def evalPolynomial (x : ℕ → ℤ) (p : SparsePolynomial) : ℤ :=
  (p.map fun term => term.1 * (term.2.map x).prod).sum

def step (x : ℕ → ℤ) (s : List ℤ) (i : ℕ × (ℤ × ℕ)) : List ℤ :=
  match i.1, s with
  | 0, _ => i.2.1 :: s
  | 1, _ => x i.2.2 :: s
  | 2, b :: a :: rest => (a + b) :: rest
  | 3, b :: a :: rest => (a - b) :: rest
  | 4, b :: a :: rest => (a * b) :: rest
  | _, _ => []

/-- The Diophantine root problem reduces computably to integer circuit
membership, even when the membership query always asks for zero. -/
theorem main :
    (fun p : SparsePolynomial => ∃ x : ℕ → ℤ, evalPolynomial x p = 0) ≤₀
      (fun c : Circuit => ∃ x : ℕ → ℤ, c.foldl (step x) [] = [0]) := by sorry

end OMA.S_mo_343619
