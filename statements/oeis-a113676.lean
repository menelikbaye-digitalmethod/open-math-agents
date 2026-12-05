import Mathlib

/-! # Golomb's sequence split into rows, OEIS A113676

Floor van Lamoen and Paul D. Hanna proposed two identities for the row lengths
and the last entries in 2005. The finite prefixes below are the rows of
Levine's array A014643. Their limit is Golomb's self-describing sequence
A001462. See Claes and Miyamoto, *Golombic and Levine sequences*, §1,
https://arxiv.org/abs/2602.10992, for this prefix construction.
-/

namespace OMA.S_oeis_a113676

/-- Deploy multiplicities starting with the label `s`. -/
def deploy : Nat → List Nat → List Nat
  | _, [] => []
  | s, x::xs => List.replicate x s ++ deploy (s+1) xs

/-- Beginning with the second row of A014643, successive deployments give
increasing prefixes of the self-describing Golomb word. -/
def levinePrefix : Nat → List Nat
  | 0 => [1,2]
  | k+1 => deploy 1 (levinePrefix k)

/-- The zero-based Golomb sequence. The chosen prefix has at least `i+2` terms. -/
def golomb (i : Nat) := ((levinePrefix i)[i]?).getD 0

def segment (start len : Nat) : List Nat :=
  (List.range len).map fun j => golomb (start+j)

/-- The state for row `k+2` is its start in the unmodified Golomb word and
its entries. Row one consists of 1. Skip the first of the two 2s before row
two. Each subsequent row takes as many consecutive terms as the previous sum. -/
def state : Nat → Nat × List Nat
  | 0 => (2,segment 2 1)
  | k+1 =>
    let (i,row) := state k
    (i+row.length,segment (i+row.length) row.sum)

def golombRow : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | k+2 => (state k).2

/-- Final entry of Levine's one-based rows, starting with [1,1]. -/
def levine : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k+2 => (levinePrefix k).getLastD 0

theorem main : (∀ k : Nat, (golombRow (k+2)).length + levine (k+3) = levine (k+4)) ∧
    ((golombRow 1).getLastD 0 = levine 1 ∧
      ∀ k : Nat, (golombRow (k+2)).getLastD 0 = levine (k+3)) := by
  sorry

end OMA.S_oeis_a113676
