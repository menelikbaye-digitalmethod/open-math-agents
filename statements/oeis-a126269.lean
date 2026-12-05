import Mathlib

/-!
# Dincer's Huffman code lengths for frequencies 1,...,n

The queue is sorted in increasing weight. Following Sean A. Irvine's
published implementation, a newly created node comes after all equal
weights. Its rank in the new queue is therefore the number of remaining
weights at most its weight. Following the rank of a single leaf, each
merge that includes its current node adds exactly one edge to its eventual
root path. The initial rank of leaf i is i−1. The sequence's first index is 3.

Sources: https://oeis.org/A126269, https://oeis.org/A033484, https://oeis.org/A068156
and https://github.com/archmageirvine/joeis/blob/master/src/irvine/oeis/a126/A126269.java .
-/

namespace OMA.S_oeis_a126269

def sorted (l : List ℕ) := l.mergeSort (· ≤ ·)

def depth (q : List ℕ) (k : ℕ) : ℕ :=
  match q with
  | [] | [_] => 0
  | a::b::l =>
    let w := a+b
    let r := l.countP (fun y ↦ y ≤ w)
    let next := sorted (w::l)
    if k<2 then 1+depth next r
    else depth next (if k-2<r then k-2 else k-2+1)
termination_by q.length
decreasing_by all_goals simp [sorted]

def hcl (n i : ℕ) := depth (List.range' 1 n) (i-1)
def qualifies (n : ℕ) : Prop := 3 ≤ n ∧ hcl n n < hcl n (n-1)
noncomputable def a (n : ℕ) := if n<3 then 0 else Nat.nth qualifies (n-3)

def Statement : Prop :=
  (∀ n, qualifies n ↔ ∃ h, 1 ≤ h ∧ (n=3*2^h-3 ∨ n=3*2^h-2)) ∧
  (∀ k : ℕ, 2 ≤ k → a (2*k)=3*2^(k-1)-2 ∧ a (2*k-1)=3*2^(k-1)-3) ∧
  (let x : PowerSeries ℤ := PowerSeries.X
   PowerSeries.mk (fun n ↦ (a n:ℤ))*((1-x)*(1+x)*(1-2*x^2)) =
     x^3*(3+4*x-2*x^3)) ∧
  (∀ n : ℕ, 6<n → (a n:ℤ)=3*a (n-2)-2*a (n-4)) ∧
  ∀ n : ℕ, 2<n → (a n:ℝ)= -5/2+(-1:ℝ)^n/2+
    3*(2:ℝ)^(((n:ℝ)-5)/2)*(2-2*(-1:ℝ)^n+Real.sqrt 2+(-1:ℝ)^n*Real.sqrt 2)

theorem main : Statement := by sorry
end OMA.S_oeis_a126269
