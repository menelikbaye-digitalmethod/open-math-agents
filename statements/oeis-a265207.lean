import Mathlib

/-!
# Marian Kraus's square and triangle rings (OEIS A265207)

Use the axes and side length of the squares of the new ring. An old unit square
centered at (p+1/2,q+1/2) becomes a diamond centered at (p+q+1,p-q), with
vertices one step along each axis. It occupies half of each of the four grid
cells at this center. Completing each exposed half with the prescribed triangle
therefore fills exactly those cells which contain an old half. The empty cells
sharing a side with this filled region receive the new squares.

After the first rotation the central square is the diamond with center (0,0).
Its triangles fill a 2 by 2 block. Cell indices below are lower-left corners.
The center square has ring number zero. Barker's generating function places
this square at exponent one, as in the OEIS offset.

Source: https://oeis.org/A265207 and Marian Kraus's associated illustration.
-/
namespace OMA.S_oeis_a265207

abbrev Region := ℤ → ℤ → Prop

def cover (r : Region) (i j : ℤ) : Prop :=
  ∃ p q : ℤ, r p q ∧ (i=p+q ∨ i=p+q+1) ∧ (j=p-q ∨ j=p-q-1)

def expand (r : Region) (i j : ℤ) : Prop :=
  r i j ∨ r (i-1) j ∨ r (i+1) j ∨ r i (j-1) ∨ r i (j+1)

def core : ℕ → Region
  | 0 => fun i j => (i= -1 ∨ i=0) ∧ (j= -1 ∨ j=0)
  | n+1 => cover (expand (core n))

noncomputable def a : ℕ → ℤ
  | 0 => 1
  | n+1 => Nat.card {v : ℤ × ℤ // expand (core n) v.1 v.2 ∧ ¬core n v.1 v.2}

/-- Barker uses the one-based OEIS index in both real-power formulas. -/
noncomputable def barker (n : ℕ) : Prop :=
  let t : ℝ := n
  let e := (-1:ℝ)^n
  let b : ℝ := a (n-1)
  b = -20+(2:ℝ)^((t-1)/2)*(10-10*e+7*Real.sqrt 2+7*e*Real.sqrt 2) ∧
  b = 5*(2:ℝ)^(t/2+1/2)-5*e*(2:ℝ)^(t/2+1/2)+7*(2:ℝ)^(t/2)+7*e*(2:ℝ)^(t/2)-20

theorem main : (a 0=1 ∧ a 1=8 ∧ a 2=20) ∧
    (∀ n, a (n+3)=2*a (n+1)+20) ∧
    (∀ n, a (n+4)=a (n+3)+2*a (n+2)-2*a (n+1)) ∧
    (∀ k, a (2*k+1) = 28*(2:ℤ)^k-20 ∧ a (2*k+2) = 40*(2:ℤ)^k-20) ∧
    (∀ n, a (n+1) =
       4*(∑ k ∈ Finset.range ((n+2)/2), (2:ℤ)^(k+1)) +
       6*(∑ k ∈ Finset.range ((n+1)/2), (2:ℤ)^(k+1))) ∧
    (∀ n, 2 ≤ n → barker n) ∧
    (let x : PowerSeries ℤ := PowerSeries.X
     (1-x)*(1-2*x^2)*PowerSeries.mk (fun n => if n=0 then 0 else a (n-1)) =
       x*(1+7*x+10*x^2+2*x^3)) := by sorry

end OMA.S_oeis_a265207
