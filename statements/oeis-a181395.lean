import Mathlib

/-!
# OEIS A181395: Howroyd's conjectured generating function for summed lengths of rook paths on a 4 by n board

Source: https://oeis.org/A181395, revision 10 (January 6, 2020), entry by David Scambler
(October 17, 2010). The generating function is conjectured in the entry by Andrew Howroyd
(January 6, 2020).
a(n) is the sum of the lengths of all self-avoiding rook paths on a 4 by n board from one corner to
the diagonally opposite corner. A path is a list of distinct cells, consecutive cells sharing a side,
from (0, 0) to (3, n - 1); its length is its number of steps. The entry conjectures that the
generating function of a(n), with a(0) = 0, is x (1 - x) P(x) / (D1(x)^2 D2(x)^2) for the polynomials
P, D1, D2 below. It is stated as the coefficientwise identity D1^2 D2^2 * (sum of a(n) x^n) =
x (1 - x) P(x), which is equivalent because the denominator has constant term 1.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a181395

open scoped BigOperators

abbrev Vertex (n : ℕ) := Fin 4 × Fin n

def Adjacent {n : ℕ} (p q : Vertex n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- A self-avoiding rook path as its list of vertices: no vertex twice, consecutive vertices
adjacent, first vertex the corner (0, 0) and last vertex the opposite corner (3, n - 1). -/
def IsRookPath {n : ℕ} (p : List (Vertex n)) : Prop :=
  p.Nodup ∧ p.IsChain Adjacent ∧
    p.head?.map (fun v => (v.1.val, v.2.val)) = some (0, 0) ∧
    p.getLast?.map (fun v => (v.1.val, v.2.val)) = some (3, n - 1)

/-- The sum of the lengths (numbers of edges) of all such paths on the 4 by n board. -/
noncomputable def lengthSum (n : ℕ) : ℤ := by
  classical
  exact ∑ p : {l : List (Vertex n) // l.Nodup},
    if IsRookPath p.1 then (p.1.length : ℤ) - 1 else 0

def firstFactor : List ℤ := [1, -8, 15, -5, -9, 2, 1]

def secondFactor : List ℤ := [1, -4, 7, -3, -7, 2, 1]

def innerNumerator : List ℤ :=
  [3, -29, 51, 595, -3879, 9553, -8366, -8026, 22931, -13117, -5593,
    7955, -6118, 6842, 1884, -6824, 519, 1991, -206, -230, 13, 9]

def mulCoeffs (left right : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin (left.length + right.length - 1) =>
    ∑ j ∈ Finset.range (k.val + 1), left.getD j 0 * right.getD (k.val - j) 0

def denominator : List ℤ :=
  let base := mulCoeffs firstFactor secondFactor
  mulCoeffs base base

def numerator : List ℤ := mulCoeffs [0, 1, -1] innerNumerator

theorem main :
    ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), denominator.getD j 0 * lengthSum (k - j)) =
      numerator.getD k 0 := by
  sorry

end OMA.S_oeis_a181395
