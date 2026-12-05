import Mathlib

/-!
# The rational-number tree in A232890

Generations are read from left to right. Within a generation, reversing
before and after deduplication retains the first occurrence of each new
rational. Depth zero contains 0 and all positions in the concatenated
sequence start at one. The four assertions are due to Clark Kimberling.

Source: https://oeis.org/A232890.
-/

namespace OMA.S_oeis_a232890

def children (x : ℚ) := if x+1=0 then [0] else [x+1,-1/(x+1)]

def round (seen front : List ℚ) :=
  (((front.flatMap children).filter (fun q => q ∉ seen)).reverse.dedup).reverse

def state : ℕ → List ℚ × List ℚ
  | 0 => ([0],[0])
  | n+1 => let s := state n
           let f := round s.1 s.2
           (s.1++f,f)

noncomputable def position (q : ℚ) : ℕ := by
  classical
  exact if h : ∃ n,q ∈ (state n).1 then ((state (Nat.find h)).1.idxOf q)+1 else 0

def terminal (q : ℚ) : Prop :=
  ∃ n, q ∈ (state n).2 ∧ ∀ y ∈ children q,
    y ∈ (state n).1 ++ (((state n).2.take ((state n).2.idxOf q)).flatMap children)

theorem main :
    (∀ x : ℚ, 0<x → ∀ n : ℕ,
      position (n+2+x)=position (n+1+x)+position (n+x)) ∧
    (∀ x : ℚ, 0<x → ∀ n : ℕ,
      (position (-(n+3+x)) : ℤ)+4*position (-(n+1+x)) =
        4*position (-(n+2+x))+position (-(n+x))) ∧
    (∀ n : ℕ, 0<n → terminal (-(1+1/(n:ℚ))) ∧
      (position (-(1+1/((n:ℚ)+3))) : ℤ)+position (-(1+1/(n:ℚ))) =
        2*position (-(1+1/((n:ℚ)+2)))) ∧
    (∀ n : ℕ, 3≤n →
      ((state (n-1)).2.filter (fun x => 0<x)).length=Nat.fib (n-1) ∧
      ((state (n-1)).2.filter (fun x => x<0)).length=Nat.fib (n-1)) := by
  sorry

end OMA.S_oeis_a232890
