import Mathlib

/-!
# A diagonal of the consecutive-pattern avoidance table

Source: https://oeis.org/A327722 and https://oeis.org/A242569.

The labels are 0 through n-1. We read each permutation backwards, a
bijection on all n! words. In this orientation the forbidden consecutive
block has its letters in descending order with the first two exchanged.
To enumerate all words containing it, choose the outside labels, put
those labels in any order, and insert the block in any gap of that word.
The finite union counts an arrangement with multiple occurrences once.
When n is smaller than the block length, no arrangement contains one.
Thus the factorial minus the cardinality of this set gives the original
two-parameter table. A242569 is the signed sequence n! minus twice n.
-/

namespace OMA.S_oeis_a327722

def twist : List ℕ → List ℕ
  | a :: b :: tail => b :: a :: tail
  | other => other

def descending (n : ℕ) (outside : Finset ℕ) : List ℕ :=
  ((Finset.range n \ outside).sort (· ≤ ·)).reverse

def block (n : ℕ) (outside : Finset ℕ) : List ℕ := twist (descending n outside)

def gaps (w b : List ℕ) : Finset (List ℕ) :=
  (Finset.range (w.length+1)).image (fun i => w.take i ++ b ++ w.drop i)

def placements (n : ℕ) (outside : Finset ℕ) : Finset (List ℕ) :=
  (outside.sort (· ≤ ·)).permutations.toFinset.biUnion (fun w => gaps w (block n outside))

def forbidden (m n : ℕ) : Finset (List ℕ) :=
  if n < m+3 then ∅ else
    ((Finset.range n).powersetCard (n-(m+3))).biUnion (placements n)

def T (m n : ℕ) : ℤ := (n.factorial : ℤ) - (forbidden m n).card

def a242569 (n : ℕ) : ℤ := (n.factorial : ℤ) - 2*n

theorem main : ∀ m : ℕ, T m (m+4) = a242569 (m+4) := by
  sorry

end OMA.S_oeis_a327722
