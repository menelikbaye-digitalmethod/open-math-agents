import Mathlib
/-! # Modified Gram–Schmidt
Source: https://mathoverflow.net/questions/68137

A one-error floating point model: the squared norm of the first column is
computed as 1 instead of 1 + ε²; all subsequent operations are exact.
This isolates the cancellation mechanism (without claiming that MGS is
exactly orthogonal in floating point). The error can be arbitrarily small,
CGS retains a fixed angular defect, and every MGS angular defect tends to zero.
Projections use unnormalized vectors.
-/
namespace OMA.S_mo_68137
noncomputable section
abbrev V := Fin 3 → ℝ
def dot (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def angleError (x y : V) : ℝ := (dot x y)^2 / (dot x x * dot y y)
def a (e : ℝ) : V := ![1,e,0]
def b (e : ℝ) : V := ![1,0,e]
def c : V := ![1,0,0]
def second (e : ℝ) : V := b e - (dot (a e) (b e) / 1) • a e
def firstSub (e : ℝ) : V := c - (dot (a e) c / 1) • a e
def classical (e : ℝ) : V := firstSub e -
  (dot (second e) c / dot (second e) (second e)) • second e
def modified (e : ℝ) : V := firstSub e -
  (dot (second e) (firstSub e) / dot (second e) (second e)) • second e

theorem main :
  (∀ e : ℝ, 0 < e →
    second e = ![0,-e,e] ∧ classical e = ![0,-e,0] ∧
    modified e = ![0,-e/2,-e/2] ∧
    second e ≠ 0 ∧ classical e ≠ 0 ∧ modified e ≠ 0 ∧
    angleError (second e) (classical e) = 1/2 ∧
    dot (second e) (modified e) = 0 ∧
    angleError (a e) (second e) ≤ e^2 ∧
    angleError (a e) (modified e) ≤ e^2) ∧
  (∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧
    |dot (a e) (a e) - 1| < δ ∧
    angleError (second e) (classical e) = 1/2 ∧
    angleError (second e) (modified e) = 0 ∧
    angleError (a e) (second e) < δ ∧
    angleError (a e) (modified e) < δ) := by sorry
end
end OMA.S_mo_68137
