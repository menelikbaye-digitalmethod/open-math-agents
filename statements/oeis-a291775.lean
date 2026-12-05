import Mathlib

/-!
# Domination in the Sierpiński carpet graph

Source: https://oeis.org/A291775
Conjecture: Allan Bickle, August 10, 2024.
Credit: @sarveshkapre

Each refinement replaces every grid cell by the eight cells of its
3-by-3 subdivision outside the center. Graph adjacency is horizontal
or vertical lattice adjacency. The asserted minimum is attained by
an independent dominating set.
-/

namespace OMA.S_oeis_a291775

abbrev Cell := ℤ × ℤ

def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

def cells : ℕ → Finset Cell
  | 0 => {(0,0)}
  | n+1 => ((cells n) ×ˢ offsets).image refineCell

def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

def dominates (n : ℕ) (D : Finset Cell) : Prop :=
  ∀ p ∈ cells n, ∃ q ∈ D, p=q ∨ adjacent p q

def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

def exactMinimum (n k : ℕ) : Prop :=
  (∀ D : Finset Cell, D ⊆ cells n → dominates n D → k ≤ D.card) ∧
    ∃ D : Finset Cell, D ⊆ cells n ∧ dominates n D ∧ independent D ∧ D.card=k

theorem main : ∀ n : ℕ, 2 ≤ n → exactMinimum n (2^(3*n-2)+2) := by
  sorry

end OMA.S_oeis_a291775
