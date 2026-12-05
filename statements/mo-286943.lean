import Mathlib

/-!
# Minimal CNOT decomposition of the two-bit swap
The question asks for short decompositions into elementary CNOT operations.
For two bits, swapping the bits takes three CNOTs: the displayed three-gate
composition works, while no composition of zero, one, or two such gates
works on every input.

Source: https://mathoverflow.net/questions/286943
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286943

def gate (b : Bool) (v : Bool × Bool) : Bool × Bool :=
  if b then (Bool.xor v.1 v.2, v.2) else (v.1, Bool.xor v.1 v.2)

def swap (v : Bool × Bool) : Bool × Bool := (v.2, v.1)

theorem main : (∀ v, gate false (gate true (gate false v)) = swap v) ∧
    (∃ v, v ≠ swap v) ∧
    (∀ i, ∃ v, gate i v ≠ swap v) ∧
    (∀ i j, ∃ v, gate i (gate j v) ≠ swap v) := by sorry

end OMA.S_mo_286943