import Mathlib

namespace OMA.S_oeis_a242514

/-- Counts of ordered walks of exactly n knight moves on the infinite board.
These definitions are the ones used for the knight-distance ball in PR 54630. -/
def ways : ℕ → ℤ → ℤ → ℕ
  | 0, x, y => if x=0 ∧ y=0 then 1 else 0
  | n+1, x, y =>
    ways n (x-2) (y-1) + ways n (x-2) (y+1) +
    ways n (x-1) (y-2) + ways n (x-1) (y+2) +
    ways n (x+1) (y-2) + ways n (x+1) (y+2) +
    ways n (x+2) (y-1) + ways n (x+2) (y+1)

def Shortest (n : ℕ) (x y : ℤ) : Prop :=
  0 < ways n x y ∧ ∀ m < n, ways m x y=0


/-- A242512's diagonal-hugging endpoint for distances at least two. -/
def dx (d : ℕ) : ℤ := (3*(d:ℤ)-3)/2
def dy (d : ℕ) : ℤ := (3*(d:ℤ)-4)/2
def diagCount (d : ℕ) := ways d (dx d) (dy d)
/-- Ceiling of 2(N+1)/3. -/
def radius (N : ℕ) := (2*N+4)/3

def Statement : Prop := ∀ N : ℕ, 5<N →
  let d:=radius N
  |dx d| ≤ (N:ℤ) ∧ |dy d| ≤ (N:ℤ) ∧ Shortest d (dx d) (dy d) ∧
  ∀ x y : ℤ, |x|≤(N:ℤ) → |y|≤(N:ℤ) → ∀ m, Shortest m x y → ways m x y ≤ diagCount d

theorem main : Statement := by sorry
end OMA.S_oeis_a242514
