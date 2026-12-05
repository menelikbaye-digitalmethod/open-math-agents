import Mathlib

/-!
Kimberling's A247630 and its row triangle A247629 give two different ground
rules. The heading forbids every horizontal step on the axis. The tabulated
triangle and its Mathematica recurrence allow them after the first move.
We model both with finite sets of actual step words. The most recent step
is stored first. The tabulated ground rule permits a final flat step of width
two when there is already a nonempty prefix.
Positive-height transitions and the left-to-right interpretation of these words
follow the adjacent A247623 formalization (open-math-agents PR 45042).
-/
namespace OMA.S_oeis_a247630
open Finset

inductive Step | up | down | flat deriving DecidableEq
def prepend (s : Step) : List Step ↪ List Step := ⟨List.cons s,fun _ _ h ↦ (List.cons.inj h).2⟩

def paths (groundFlats : Bool) : ℕ → ℕ → Finset (List Step)
  | 0,h => if h=0 then {[]} else ∅
  | n+1,0 => (paths groundFlats n 1).map (prepend .down) ∪
      (match n with
       | 0 | 1 => ∅
       | k+2 => if groundFlats then (paths groundFlats (k+1) 0).map (prepend .flat) else ∅)
  | n+1,h+1 => (paths groundFlats n h).map (prepend .up) ∪ (paths groundFlats n (h+2)).map (prepend .down) ∪
      (match n with
       | 0 => ∅
       | k+1 => (paths groundFlats k (h+1)).map (prepend .flat))
termination_by n _ => n


def rowSum (groundFlats : Bool) (n : ℕ) :=
  ∑ h ∈ range (n+1), (paths groundFlats n h).card

def recurrenceValue (u : ℕ → ℕ) (n : ℕ) : ℤ :=
  -((n:ℤ)+1)*(n-2:ℤ)*u n - ((n:ℤ)-1)*(n-4:ℤ)*u (n-1)
  + 2*(3*(n:ℤ)-2)*(n-2:ℤ)*u (n-2) + 2*(3*(n:ℤ)-5)*(n-3:ℤ)*u (n-3)
  + (-(n:ℤ)^2+7*n-2)*u (n-4) - ((n:ℤ)-1)*(n-6:ℤ)*u (n-5)

def Statement : Prop := (∀ n : ℕ, 6 ≤ n → recurrenceValue (rowSum true) n = 0) ∧
  recurrenceValue (rowSum true) 5 = 4 ∧ recurrenceValue (rowSum false) 5 = 26 ∧
  recurrenceValue (rowSum false) 6 = 50 ∧ ∀ k : ℕ, recurrenceValue (rowSum false) (4*k+5) % 4 = 2

theorem main : Statement := by sorry
end OMA.S_oeis_a247630
