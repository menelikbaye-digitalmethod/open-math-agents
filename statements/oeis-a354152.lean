import Mathlib

/-!
# OEIS A354152 and the ménage numbers at even indices

Source: https://oeis.org/A354152
Comparison sequence: https://oeis.org/A000179
Credit: @jiyongparkphysics

The conjecture displayed in the OEIS entry is a(2k) = A000179(2k) + 2 for
k > 1. The offsets are circular: on Fin n, finRotate n sends each position
to its successor modulo n, and its inverse sends it to its predecessor.
For n ≥ 2, A000179 counts permutations avoiding the fixed position and its
successor. Only n ≥ 4 occurs here. A subsequent paper proof appears in
Antônio Augusto André, Unranking S-avoiding permutations with two forbidden
offsets, arXiv:2610.23958, Theorem 6.3. This formalization treats the conjecture as a known
result following André's preprint.
-/

namespace OMA.S_oeis_a354152

/-- Count permutations avoiding the two specified forbidden columns in every row. -/
def countAvoid (n : ℕ) (f g : Fin n → Fin n) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    fun p => ∀ i, p i ≠ f i ∧ p i ≠ g i).card

/-- OEIS A354152 forbids cyclic offsets +1 and -1. -/
def a (n : ℕ) : ℕ := countAvoid n (finRotate n) (finRotate n).symm

/-- Permutation definition of OEIS A000179 in its range n ≥ 2. -/
def menagePerm (n : ℕ) : ℕ := countAvoid n id (finRotate n)

theorem main : ∀ k : ℕ, 1 < k → a (2*k) = menagePerm (2*k) + 2 := by
  sorry

end OMA.S_oeis_a354152

