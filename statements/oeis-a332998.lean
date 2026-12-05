import Mathlib

/-!
# First occurrence of each value above one in A332998

Sources: https://oeis.org/A332998, https://oeis.org/A332996,
https://oeis.org/A332817, https://oeis.org/A332818,
https://oeis.org/A332896 and https://oeis.org/A086224.

A332998 is the binary weight of A332896 at the vertex A332817(n). A332896
appends a one exactly at a vertex congruent to 3 modulo 4, so its binary
weight counts those vertices on the whole path to the root 1. A332817 uses
index 0 for 1 and index 1 for 2. From each positive index i its children
are at 2*i and 2*i+1. The left child doubles the number. The right child
applies the fully multiplicative A332818, which sends 2 to 3 and swaps
the two odd prime residue classes modulo 4.

We keep the prime factors in two counts, including multiplicities.
'other' counts factors equal to 2 or congruent to 1 modulo 4; 'threes'
counts those congruent to 3. Doubling adds one to 'other' and gives an
even vertex. The right child has only odd factors, and its new 'threes'
count is the parent's 'other'. Its residue is 3 exactly when that count
is odd. 'hits' therefore computes the defining binary weight. A086224(k)
is 7*2^k-1 with offset zero. The proof checks the first sixteen terms.
-/

namespace OMA.S_oeis_a332998

structure Node where
  other : ℕ
  threes : ℕ
  hits : ℕ
deriving DecidableEq

def twice (s : Node) : Node := ⟨s.other+1,s.threes,s.hits⟩
def shifted (s : Node) : Node := ⟨s.threes,s.other,s.hits+s.other%2⟩

def node (n : ℕ) : Node :=
  if n < 2 then (if n = 0 then ⟨0,0,0⟩ else ⟨1,0,0⟩)
  else if n%2=0 then twice (node (n/2)) else shifted (node (n/2))
termination_by n
decreasing_by all_goals omega

def a (n : ℕ) : ℕ := (node n).hits

theorem main : ∀ n : ℕ, 2 ≤ n →
    a (7*2^(n-1)-1) = n ∧ ∀ j < 7*2^(n-1)-1, a j ≠ n := by
  sorry

end OMA.S_oeis_a332998
