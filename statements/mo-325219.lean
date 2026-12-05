import Mathlib
/-! # Succinct circuits and NEXPTIME-complete problems
https://mathoverflow.net/questions/325219

An example for both directions of the space–time tradeoff: tabulation in the
unit-cost semigroup model. In the free monogenic semigroup, represent an element
by its positive exponent; the semigroup operation adds exponents. The compact
description is a generator and an address width k (which may be unary). The
query at address i requests the i-th repeated square of the generator. Count
semigroup elements as words, and count semigroup operations, not bit operations.
The expanded representation is a random-access table of all answers.
-/
namespace OMA.S_mo_325219
/-- Exponents available in registers after n multiplications, retaining all
intermediates. Initially only the generator (exponent one) is available. -/
inductive Registers : Nat → List Nat → Prop
| start : Registers 0 [1]
| step {n r a b} : Registers n r → a ∈ r → b ∈ r → Registers (n+1) ((a+b)::r)

theorem main : ∀ k : Nat, ∃ table : Fin (2^k) → Nat,
    (∀ i, table i = 2^i.val) ∧
    (∀ i, ∃ r, Registers i.val r ∧ table i ∈ r) ∧
    (∀ (i : Fin (2^k)) (n : Nat) (r : List Nat), Registers n r → table i ∈ r → i.val ≤ n) ∧
    (∃ i, i.val + 1 = 2^k ∧ ∀ n r, Registers n r → table i ∈ r → 2^k ≤ n+1) := by sorry
end OMA.S_mo_325219
