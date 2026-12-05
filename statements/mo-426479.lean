import Mathlib

/-!
# First returns along edges of the degree-three honeycomb graph

Each even vertex has coordinates in ℤ². The three edges to the odd
sublattice have labels with offsets (0,0), (1,0), (0,1). A two-edge walk
with labels (a,b) has displacement offset(a)−offset(b). The nine choices
are distinct even when they have the same displacement. An odd-time visit
cannot return to the starting even vertex.

Source: https://mathoverflow.net/questions/426479.
-/
namespace OMA.S_mo_426479
open Finset
abbrev Move := Fin 3 × Fin 3

def offset (a : Fin 3) : ℤ × ℤ := (if a=1 then 1 else 0, if a=2 then 1 else 0)
def delta (a : Move) := offset a.1-offset a.2
def pos (w : List Move) := (w.map delta).sum

def words (n : ℕ) : Finset (List Move) := (univ : Finset (Fin n → Move)).image List.ofFn
def loops (n : ℕ) := (words n).filter fun w => pos w=0
noncomputable def first (n : ℕ) : Finset (List Move) := by
  classical
  exact (loops n).filter fun w => ∀ j ∈ Ico 1 n, pos (w.take j) ≠ 0

theorem main :
    (∀ n : ℕ, (loops (n+1)).card =
      ∑ j ∈ range (n+1), (first (j+1)).card * (loops (n-j)).card) ∧
    (∀ n : ℕ, 9^n ≤ (n+1)^3*(first (n+2)).card ∧ (first n).card ≤ 9^n) := by
  sorry

end OMA.S_mo_426479
