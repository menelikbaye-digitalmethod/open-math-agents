import Mathlib

/-! # Coarse grid correction
https://mathoverflow.net/questions/278925

No finite two-sided estimate depending *only* on the grid sizes is possible over the stated class. Fixed grids H=1, h=1/2: use piecewise constants on one and two equal intervals. Coordinates are (mean, half-difference), an L²-orthonormal basis. `R` is averaging and `J` its L² transpose. The fine operator is the sum of symmetric interior jump penalty (eigenvalue 4 on the difference mode), a central transport face term (half-jump of trial times mean of test), and negative reaction -1/t. These are the P0 terms of diffusion with natural boundary conditions, transport in strong DG form with central interior trace and interior boundary trace, and reaction. The coarse operator is the Galerkin compression. The Gårding estimate controls the broken diffusion energy (here just the jump penalty) modulo an L² shift.
-/
namespace OMA.S_mo_278925
noncomputable section
abbrev V := ℝ × ℝ
def dot (x y : V) := x.1*y.1 + x.2*y.2
def R (x : V) := x.1
def J (s : ℝ) : V := (s,0)
def A (t : ℝ) (x : V) : V := (-(1/t)*x.1+x.2, (4-1/t)*x.2)
def coarse (t s : ℝ) := R (A t (J s))
def inv (t s : ℝ) := -t*s
def Q (t : ℝ) (x : V) := dot (J (inv t (R (A t x)))) x

theorem main : ∀ B : ℝ, ∃ t : ℝ, 1 ≤ t ∧
    (∀ s, inv t (coarse t s) = s ∧ coarse t (inv t s) = s) ∧
    (∀ x, 2*x.2^2 ≤ dot (A t x) x + 2*dot x x) ∧
    (∃ x y, dot (A t x) y ≠ dot x (A t y)) ∧
    (∃ x y, dot (A t x) x < 0 ∧ 0 < dot (A t y) y) ∧
    (∃ x y, dot x x = 1 ∧ dot y y = 1 ∧ Q t x < -B ∧ B < Q t y) := by sorry
end
end OMA.S_mo_278925
