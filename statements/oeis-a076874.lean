import Mathlib

/-!
# Pfoertner's extremal square-lattice self-trapping walks

The list is in reverse chronological order, with the trap at its head. The
suffix after a vertex consists exactly of the sites visited before arriving at
it. A site with two occupied neighbors has exactly two available next steps.
The initial site and the final trapped site do not contribute to this count.

Source: https://oeis.org/A076874 and https://www.randomwalk.de/stw2d.html
-/

namespace OMA.S_oeis_a076874

abbrev Pt := ℤ × ℤ

def nbr (a : Pt) : Finset Pt :=
  {(a.1+1,a.2),(a.1-1,a.2),(a.1,a.2+1),(a.1,a.2-1)}

def touch (a : Pt) (s : Finset Pt) : ℕ := ((nbr a) ∩ s).card

def two : List Pt → ℕ
  | [] => 0
  | a :: p => (if touch a p.toFinset = 2 then 1 else 0) + two p

def Walk (p : List Pt) : Prop :=
  p.Nodup ∧ p.IsChain (fun a b => b ∈ nbr a)

def Trapped : List Pt → Prop
  | [] => False
  | a :: p => touch a p.toFinset = 4

def score (n : ℕ) : ℕ := n - 2 - Nat.sqrt (4*n+1)

theorem main : ∀ n : ℕ, 7 ≤ n →
    IsGreatest {k : ℕ | ∃ p : List Pt, p.length = n+1 ∧ Walk p ∧ Trapped p ∧ two p = k}
      (score n) := by
  sorry

end OMA.S_oeis_a076874
