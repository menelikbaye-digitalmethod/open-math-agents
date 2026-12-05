import Mathlib

/-!
# Largest successive gap in the least run-length encoded partition

For a partition p₁ ≤ ⋯ ≤ pₕ, the data store h, its largest part w, and the
successive gaps g(i)=pᵢ₊₁−pᵢ for 1≤i<h. Admissibility makes the smallest
part positive. The encoder writes runs from left to right, starting with
ones and finishing with the run of length p₁. The source decodes these
same runs in the opposite direction.
-/

namespace OMA.S_oeis_a227786
open Finset

structure Shape where
  h : ℕ
  w : ℕ
  g : ℕ → ℕ

def used (s : Shape) := ∑ i ∈ range s.h, s.g i
def deficit (s : Shape) := ∑ i ∈ range s.h, i*s.g i

def Valid (s : Shape) : Prop := 0 < s.h ∧ s.g 0=0 ∧
  (∀ i, s.h ≤ i → s.g i=0) ∧ used s < s.w

/-- At position j+1, subtract from the largest part the gaps after j+1. -/
def mass (s : Shape) := ∑ j ∈ range s.h, (s.w - ∑ i ∈ Ico (j+1) s.h, s.g i)

def width (s : Shape) := s.h+s.w-1

/-- Number of extra bits in the j-th run, indexing the first run by 1. -/
def extra (s : Shape) (j : ℕ) := if j=s.h then s.w-1-used s else s.g (s.h-j)

def bits (s : Shape) : List Bool := (List.range s.h).flatMap fun i =>
  List.replicate (1+extra s (i+1)) (decide (i%2=0))

def code (s : Shape) := (bits s).foldl (fun n b => 2*n+Bool.toNat b) 0

def Least (s : Shape) : Prop := Valid s ∧ ∀ t, Valid t → mass t=mass s → code s ≤ code t

def maxGap (s : Shape) := (range s.h).sup s.g

theorem main :
    (∀ n : ℕ, 0 < n → ∃ s : Shape, mass s=n ∧ Least s) ∧
    ∀ s : Shape, Least s → maxGap s ≤ 2 ∧
      (maxGap s=2 ↔ ∃ k : ℕ, 3 ≤ k ∧ mass s + 2 + ((k+1)%2) = k^2) := by
  sorry

end OMA.S_oeis_a227786
