import Mathlib

/-!
# A Hamiltonian cycle in the Cayley graph of A_4 on the 3-cycles through 1

The question considers the Cayley graph of the alternating group A_n with
generating set S of the 3-cycles containing the point 1 (for n = 4:
(1,2,3), (1,2,4), (1,3,2), (1,4,2), (1,3,4), (1,4,3)), and describes a
Hamiltonian cycle for n = 4, found by multiplying successively on the right
by the twelve listed 3-cycles
(1,2,3),(1,2,3),(1,2,4),(1,2,4),(1,3,2),(1,3,2),(1,4,2),(1,4,2),(1,3,2),(1,4,2),(1,2,3),(1,2,4).
This statement formalizes exactly that explicit n = 4 case (points 1..4 are
written 0..3, and (a,b,c) is the permutation a -> b -> c -> a): each multiplier
is a 3-cycle through the point 1, the twelve partial products e, g1, g1 g2, ...,
g1 ... g11 are pairwise distinct, they are exactly the even permutations of
four points, and the product of all twelve is the identity. It does not address
higher n, nor the edge-disjoint decomposition question.

Source: https://mathoverflow.net/questions/424086

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_424086

/-- The 3-cycle a -> b -> c -> a as a permutation of four points. -/
def cyc3 (a b c : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap a c * Equiv.swap a b

/-- The twelve multipliers, given as pairs (b, c) meaning the 3-cycle (point 1, b, c). -/
def pairs : List (Fin 4 × Fin 4) :=
  [(1, 2), (1, 2), (1, 3), (1, 3), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 2), (1, 3)]

/-- The multipliers as permutations. -/
def mults : List (Equiv.Perm (Fin 4)) := pairs.map (fun q => cyc3 0 q.1 q.2)

/-- Partial products e, g1, g1 g2, ... (right multiplication). -/
def partial_ (k : ℕ) : Equiv.Perm (Fin 4) := (mults.take k).prod

theorem main :
    (∀ q ∈ pairs, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2) ∧
    (∀ i j : Fin 12, partial_ i = partial_ j → i = j) ∧
    (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, partial_ k = g) ∧
    (∀ k : Fin 12, Equiv.Perm.sign (partial_ k) = 1) ∧
    partial_ 12 = 1 := by sorry

end OMA.S_mo_424086
