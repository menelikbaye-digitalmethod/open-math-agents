import Mathlib

/-!
# Combinatorial bases of simple Lie algebras

Source: https://mathoverflow.net/questions/441200
Credit: @zarnab222-dev

The source asserts: the algebra so_6(C) = sl_4(C) also has a basis x_1, ..., x_15 with the
following property: there are 20 ordered triples (listed in the source) such that
[x_i,x_j]=x_k, [x_j,x_k]=x_i, [x_k,x_i]=x_j if (i,j,k) is one of these 20 triples, while all other
brackets of the basis elements are zero.
This states that claim for so_6(C) realised as the complex 6 x 6 skew-symmetric matrices with the
commutator bracket: there are 15 linearly independent skew-symmetric matrices x_1, ..., x_15
(a basis, as this space has dimension 15) with these brackets. Indices follow the source
(1 to 15); a pair i, j that does not occur together in any of the 20 triples has zero bracket
(the remaining brackets, of pairs inside a triple, are fixed by the triple and antisymmetry).
-/

namespace OMA.S_mo_441200

/-- The 20 ordered triples of the source. -/
def triples : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 3), (1, 4, 5), (1, 6, 7), (1, 8, 9), (2, 6, 10), (2, 8, 11), (2, 12, 5), (3, 4, 12),
   (3, 7, 10), (3, 9, 11), (4, 7, 14), (4, 15, 9), (5, 8, 15), (5, 14, 6), (6, 8, 13), (7, 9, 13),
   (10, 11, 13), (10, 14, 12), (11, 12, 15), (13, 15, 14)]

/-- `i` and `j` both occur in a common triple. -/
def together (i j : ℕ) : Prop :=
  ∃ t ∈ triples, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2)

theorem main : ∃ x : ℕ → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i ∈ Finset.Icc 1 15, (x i).transpose = -(x i)) ∧
    LinearIndependent ℂ (fun i : Fin 15 => x (i.val + 1)) ∧
    (∀ t ∈ triples,
      x t.1 * x t.2.1 - x t.2.1 * x t.1 = x t.2.2 ∧
      x t.2.1 * x t.2.2 - x t.2.2 * x t.2.1 = x t.1 ∧
      x t.2.2 * x t.1 - x t.1 * x t.2.2 = x t.2.1) ∧
    (∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15, ¬ together i j →
      x i * x j - x j * x i = 0) := by
  sorry

end OMA.S_mo_441200
