import Mathlib

/-!
# A035026: Number of times that i and 2n-i are both prime, for i = 1, ..., 2n-1.

Source: https://oeis.org/A035026
Credit: @jsnider3

Robert G. Wilson v, Dec 15 2016:
Conjectured last occurrence of k: 1, 3, 6, 19, 34, 31, 64, 61, 76, 79, 94, 83, 166, 199, 136, 181, 184, 229, 244, 271, 316, 277, 346, 313, 301, 293, ..., .
Conjectured number occurrences of k: 1, 2, 2, 3, 6, 3, 8, 4, 7, 5, 11, 5, 11, 8, 10, 3, 17, 7, 16, 3, 13, 8, 21, 4, 12, 3, 22, 7, 20, 8, 15, ..., .

Conventions:
* The sequence has offset 1. Each ordered decomposition i + (2n-i) counts once.
* In both conjectured tables the first position is k = 0, since a(1) = 0.
  The dots supply no further explicit values. Each listed last index or count
  concerns the entire infinite sequence.
* Set.ncard counts the positive indices in a fiber. All reported counts are
  positive, so equality also requires finiteness (ncard of an infinite set is 0).
-/

namespace OMA.S_oeis_a035026

def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n)).filter fun i => i.Prime ∧ (2 * n - i).Prime).card

def occurrences (k : ℕ) : Set ℕ := {n | 0 < n ∧ a n = k}

def lastIndices : List ℕ :=
  [1, 3, 6, 19, 34, 31, 64, 61, 76, 79, 94, 83, 166, 199, 136, 181, 184, 229, 244, 271, 316, 277, 346, 313, 301, 293]

def counts : List ℕ :=
  [1, 2, 2, 3, 6, 3, 8, 4, 7, 5, 11, 5, 11, 8, 10, 3, 17, 7, 16, 3, 13, 8, 21, 4, 12, 3, 22, 7, 20, 8, 15]

theorem main : (∀ i : Fin lastIndices.length, IsGreatest (occurrences i.val) lastIndices[i]) ∧
    (∀ i : Fin counts.length, (occurrences i.val).ncard = counts[i]) := by
  sorry

end OMA.S_oeis_a035026
