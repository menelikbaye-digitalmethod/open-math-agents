import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lex
import Mathlib.Data.Bool.Basic

/-!
# OEIS A347018 and the recurrence for NIM trees

Source: https://oeis.org/A347018
Credit: @darylmartis

We use the entry's characterization by forbidden degrees on the central path.
After deleting the leaves of a caterpillar of order n ≥ 3, the original
degrees d₁,…,dₖ along the remaining path specify the tree up to reversal.
Indeed, at each position one attaches enough leaves to give that degree.
The parts dᵢ − 1 are positive and sum to n − 2. A composition is encoded
by its n − 3 gaps: false separates parts and true joins two units.
Between consecutive separators, including the two end separators, a run
of j true bits therefore denotes a vertex of degree j + 2.

The first two forbidden factors rule out a degree-three vertex adjacent to
another vertex of degree at least three, in either orientation. The third
rules out a degree-four vertex flanked by two vertices of degree at least
three. Together these are the degree-pattern exclusions in the OEIS entry.
Equivalently, each vertex of degree at least three has at least three
neighbors of degree at most two (Johnson and Saiago, Theorem 1).

The recurrence is Conjecture 3.21 of Johnson, Tsoukalas, Wesley and Zhao:
https://arxiv.org/abs/2208.05450.
-/

namespace OMA.S_oeis_a347018

def prepend (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := List.cons_injective

/-- Every separator pattern of the prescribed length. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => ((words k).map (prepend false)) ∪ ((words k).map (prepend true))

def valid (w : List Bool) : Prop :=
  let z := [false] ++ w ++ [false]
  ¬ List.IsInfix [false,true,false,true] z ∧
  ¬ List.IsInfix [true,false,true,false] z ∧
  ¬ List.IsInfix [true,false,true,true,false,true] z

instance (w : List Bool) : Decidable (valid w) := by
  unfold valid
  infer_instance

def language (k : ℕ) : Finset (List Bool) := (words k).filter valid

/-- One representative per reversal class. Orders one and two each have one tree. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 | 2 => 1
  | k + 3 => ((language k).filter (fun w => w ≤ w.reverse)).card

theorem main :
    (List.range 15).map (fun i => a (i+1)) =
      [1,1,1,2,3,5,8,14,24,43,74,134,238,433,778] ∧
    ∀ n : ℕ, 15 < n →
      a n = 2*a (n-1) + a (n-2) - 3*a (n-3) + 2*a (n-4) - a (n-5)
        - 2*a (n-6) + a (n-7) + 3*a (n-8) - 4*a (n-9) - a (n-10)
        + 2*a (n-11) - 2*a (n-12) + 2*a (n-13) + a (n-14) - a (n-15) := by
  sorry

end OMA.S_oeis_a347018
