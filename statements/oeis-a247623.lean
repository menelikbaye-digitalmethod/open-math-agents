import Mathlib

/-!
# Mathar's recurrence for little Schröder prefixes

The finite set paths n h consists of words ending at width n and height h.
The last step is stored at the head of the list. Up and down each use one
unit of width. Flat uses two, and is allowed only at positive height.
At height zero only a final down step is possible for nonempty words.
Summing over 0≤h≤n gives Kimberling's row sums A247623 of A247622.

Axel Bacher studies these same little Schröder paths in section 4.3 of
"Improving the Florentine algorithms", including the lift bijection and
uniform sampling. The recurrence below is R. J. Mathar's 2014 conjecture.

Sources: https://oeis.org/A247623, https://oeis.org/A247622,
https://arxiv.org/abs/1802.06030 .
-/

namespace OMA.S_oeis_a247623
open Finset

inductive Step | up | down | flat deriving DecidableEq
def prepend (s : Step) : List Step ↪ List Step := ⟨List.cons s,fun _ _ h ↦ (List.cons.inj h).2⟩

def paths : ℕ → ℕ → Finset (List Step)
  | 0,h => if h=0 then {[]} else ∅
  | n+1,0 => (paths n 1).map (prepend .down)
  | n+1,h+1 => (paths n h).map (prepend .up) ∪ (paths n (h+2)).map (prepend .down) ∪
      (match n with
       | 0 => ∅
       | k+1 => (paths k (h+1)).map (prepend .flat))
termination_by n _ => n

def a (n : ℕ) := ∑ h ∈ range (n+1), (paths n h).card

def Statement : Prop := ∀ n : ℕ, 5 ≤ n →
  ((n:ℤ)+1)*a n+((n:ℤ)-3)*a (n-1)+2*(-3*(n:ℤ)+2)*a (n-2)+
    2*(-3*(n:ℤ)+8)*a (n-3)+((n:ℤ)-5)*a (n-4)+((n:ℤ)-5)*a (n-5)=0

theorem main : Statement := by sorry
end OMA.S_oeis_a247623
