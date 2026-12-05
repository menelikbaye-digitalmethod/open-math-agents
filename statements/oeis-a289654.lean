import Mathlib

/-!
A289654: the 321-avoiding mesh-pattern class with initial terms 1,1,1,3,13.

Source: https://oeis.org/A289654
Source: https://groups.google.com/g/seqfan/c/9jqIgQGj8Gg
Source: Murray Tannock, Equivalence classes of mesh patterns with a dominating pattern,
Appendix B.2, 2016.
Credit: @MattGaiser

The sequence author is N. J. A. Sloane. Georg Fischer conjectured on January 7, 2026
that this sequence is the Catalan numbers
minus 2, with its first five terms replaced by 1, 1, 1, 3, 13.

Formalization notes: The thesis lists the sequence in its table of classes with the
classical pattern 321. The SeqFan calculation identifies its increasing mesh pattern
as mask 443. In the 3 by 3 grid for an increasing pair, bit 3*x+y represents the
cell with horizontal position x and vertical position y, and a set bit requires the
cell to be empty. The sequence is indexed here by permutation size, starting at 0;
OEIS uses offset 1 for the first displayed term. Thus the first five values are
stated separately and the Catalan-minus-2 formula begins at size 5. The number of
permutations is a finite cardinality, and `catalan` is Mathlib's Catalan number.
-/

namespace OMA.S_oeis_a289654

def cell {n : ℕ} (a b z : Fin n) : ℕ := if z < a then 0 else if z < b then 1 else 2

def occurs443 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j, i < j ∧ p i < p j ∧ ∀ z, z ≠ i → z ≠ j →
    Nat.testBit 443 (3 * cell i j z + cell (p i) (p j) (p z)) = false

def avoids321 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k, i < j ∧ j < k ∧ p k < p j ∧ p j < p i

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬ occurs443 p}

theorem main : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 13 ∧
    ∀ n : ℕ, 5 ≤ n → a n = catalan n - 2 := by
  sorry

end OMA.S_oeis_a289654
