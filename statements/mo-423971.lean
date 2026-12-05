import Mathlib

/-!
# A quarter-turn overlay of rhombic-dodecahedral honeycombs
Source: https://mathoverflow.net/questions/423971
Credit: @RGerhardt-Pressmind

Even and odd centers give two copies of the face-centered cubic Voronoi tessellation.
Coordinates are in the standard orthonormal frame. Strict versions select open cells.
-/
namespace OMA.S_mo_423971

abbrev I := Fin 3
abbrev V := I → ℝ
abbrev Z := I → ℤ

def colour (p : Z) := (p 0 + p 1 + p 2) % 2

def cell (p : Z) (x : V) : Prop :=
  ∀ i j : I, i ≠ j → |x i - (p i : ℝ)| + |x j - (p j : ℝ)| ≤ 1

def core (p : Z) (x : V) : Prop :=
  ∀ i j : I, i ≠ j → |x i - (p i : ℝ)| + |x j - (p j : ℝ)| < 1

def step (p q : Z) : Prop :=
  ∃ k : I, |q k - p k| = 1 ∧ ∀ j, j ≠ k → q j = p j

def origin : Z := fun _ => 0
def east : Z := ![1,0,0]
def turnZ (p : Z) : Z := ![1-p 1,p 0,p 2]
def turnV (x : V) : V := ![1-x 1,x 0,x 2]

/-- Intersection of the two square pyramids' half-space inequalities, with apices at
(0,0,0), (1,0,0) and equator vertices (1/2,±1/2,±1/2). -/
def bipyramid (x : V) : Prop :=
  |x 1| ≤ min (x 0) (1-x 0) ∧ |x 2| ≤ min (x 0) (1-x 0)

/-- Centered signed permutation carrying an arbitrary unit neighbor difference to +x. -/
def frame (p : Z) (x : V) (σ : I ≃ I) (s : ℝ) : V :=
  fun i => if i = 0 then s*(x (σ i) - (p (σ i) : ℝ)) else x (σ i) - (p (σ i) : ℝ)

theorem main :
    (∀ x : V, ∀ b : ℤ, (b = 0 ∨ b = 1) → ∃ p : Z, colour p = b ∧ cell p x) ∧
    (∀ p q : Z, (∃ x : V, core p x ∧ core q x) → p = q ∨ step p q) ∧
    (∀ p q : Z, step p q → colour p ≠ colour q ∧ ∃ x : V, core p x ∧ core q x) ∧
    (∀ p : Z, colour (turnZ p) = 1 - colour p ∧ ∀ x : V, cell (turnZ p) (turnV x) ↔ cell p x) ∧
    (∀ x : V, cell origin x ∧ cell east x ↔ bipyramid x) ∧
    (∀ p q : Z, step p q → ∃ (σ : I ≃ I) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ x : V, (cell p x ∧ cell q x) ↔ bipyramid (frame p x σ s)) ∧
    (3/4 : ℝ) ≠ 1 := by
  sorry
end OMA.S_mo_423971
