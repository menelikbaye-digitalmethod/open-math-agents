import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A256037: Triangle read by rows: number of R-class idempotents of rank k in Brauer monoid B_n.

Source: https://oeis.org/A256037
Credit: @agi2029

Jean-François Alcover (11 Feb 2019) gives (n+k-1)!!/(2k-1)!! when n+k
is even, and zero otherwise. This follows from Dolinka et al., §5.1,
Theorem 30 (https://arxiv.org/abs/1408.2021).

Rows are indexed by n ≥ 0 and columns by 0 ≤ k ≤ n (OEIS offset 0).
When the parity permits a rank-k diagram, use the Green R-class whose
upper through positions are 0 through k-1 and whose remaining upper
positions are paired consecutively. Relabelling gives the same count
for any rank-k R-class. See Dolinka et al., Corollary 26 and §5.1.

A diagram is a fixed-point-free involution on the upper and lower rows.
Stack two copies, identifying the lower row of the first with the upper
row of the second. The product pairs outer endpoints in each connected
component. On this finite graph 3*n steps suffice to test connectivity.

The double factorial at -1 is 1, encoded by an empty product of odd
factors. Direct enumeration of diagrams and their squares reproduced
the initial rows 1 / 0,1 / 1,0,1 / 0,3,0,1.
-/

namespace OMA.S_oeis_a256037

open scoped BigOperators

/-- Diagram vertices. The first coordinate is false in the upper row. -/
abbrev Vertex (n : ℕ) := Bool × Fin n

/-- Vertices after stacking two diagrams and identifying their shared row. -/
abbrev StackVertex (n : ℕ) := Fin 3 × Fin n

abbrev Diagram (n : ℕ) := Equiv.Perm (Vertex n)

def inFirstCopy {n : ℕ} (v : Vertex n) : StackVertex n :=
  (if v.1 then 1 else 0, v.2)

def inSecondCopy {n : ℕ} (v : Vertex n) : StackVertex n :=
  (if v.1 then 2 else 1, v.2)

def inOuterRows {n : ℕ} (v : Vertex n) : StackVertex n :=
  (if v.1 then 2 else 0, v.2)

/-- Neighbours of a vertex in the stack of two copies of a diagram. -/
def stackNeighbours {n : ℕ} (d : Diagram n) (v : StackVertex n) :
    List (StackVertex n) :=
  if v.1 = 0 then
    [inFirstCopy (d (false, v.2))]
  else if v.1 = 1 then
    [inFirstCopy (d (true, v.2)), inSecondCopy (d (false, v.2))]
  else
    [inSecondCopy (d (true, v.2))]

/-- Whether two stack vertices are joined by a walk of at most the given length. -/
def joinedWithin {n : ℕ} (d : Diagram n) :
    ℕ → StackVertex n → StackVertex n → Bool
  | 0, v, w => decide (v = w)
  | fuel + 1, v, w =>
    decide (v = w) ||
      (stackNeighbours d v).any (fun u => joinedWithin d fuel u w)

/-- Checks the upper mate of one vertex in the canonical rank-k R-class. -/
def correctUpperMate {n : ℕ} (d : Diagram n) (k : ℕ) (i : Fin n) : Bool :=
  let mate := d (false, i)
  if i.val < k then mate.1
  else
    let partner := if (i.val - k) % 2 = 0 then i.val + 1 else i.val - 1
    !mate.1 && decide (mate.2.val = partner)

/-- The number of idempotent diagrams in the fixed rank-k R-class. -/
def T (n k : ℕ) : ℕ :=
  if k ≤ n then
    ((Finset.univ : Finset (Diagram n)).filter fun d =>
      (∀ v : Vertex n, d (d v) = v ∧ d v ≠ v) ∧
      (∀ i : Fin n, correctUpperMate d k i = true) ∧
      (∀ v : Vertex n,
        joinedWithin d (3 * n) (inOuterRows v) (inOuterRows (d v)) = true)).card
  else 0

/-- The odd double factorial (2*r-1)!!, including (-1)!! = 1. -/
def oddDoubleFactorial (r : ℕ) : ℕ :=
  ∏ j ∈ Finset.range r, (2 * j + 1)

/-- Alcover's formula, with the source's zero entries at the other parity. -/
theorem main : ∀ n k : ℕ, k ≤ n →
    T n k =
      if (n + k) % 2 = 0 then
        oddDoubleFactorial ((n + k) / 2) / oddDoubleFactorial k
      else 0 := by
  sorry

end OMA.S_oeis_a256037
