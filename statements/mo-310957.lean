import Mathlib

/-!
# The Hölder isoperimetric problem (MathOverflow 310957)
Normalize the parameter circle to R/Z. A circle of circumference C is
obtained by multiplying target coordinates by C^a and areas by C^(2a).
The global increment condition on a periodic lift is equivalent to using
the shorter arclength on R/Z. Translation leaves the objective unchanged.

Signed enclosed area is the limit of oriented dyadic polygon areas. For
a>1/2 this is the winding-number integral: refining a polygon adds a sum
of oriented triangle indicators with summable L1 norms; away from the
limiting curve, polygonal winding stabilizes by straight-line homotopy.
The image has area zero by the standard cover by 2^n disks of radius 2^(-na).

A finite-stage optimization takes the cyclic polygon with largest shoelace
area among admissible grid data. Normalized coordinates are bounded and
the finite maximum exists. Grid data are written as periodic sequences
on the integers: by periodicity it suffices to compare the finitely many
pairs within one turn using their two circular separations.
-/
namespace OMA.S_mo_310957
open Filter Set
open scoped Topology
def det (p q : ℂ) : ℝ := p.re*q.im-p.im*q.re
noncomputable def pg (u : ℤ → ℂ) (n : ℕ) := ∑ i ∈ Finset.range (2^n), det (u i) (u (i+1)) / 2
def grid (a : ℝ) (n : ℕ) (v : ℤ → ℂ) : Prop :=
  v 0=0 ∧ Function.Periodic v ((2:ℤ)^n) ∧
    ∀ i j : ℤ, ‖v j-v i‖ ≤ (|((j:ℝ)-i)|/(2:ℝ)^n)^a
def best (a : ℝ) (n : ℕ) (v : ℤ → ℂ) : Prop :=
  grid a n v ∧ ∀ w, grid a n w → pg w n ≤ pg v n
noncomputable def node (n : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^n*x⌋
noncomputable def area (f : ℝ → ℂ) (n : ℕ) := ∑ i ∈ Finset.range (2^n),
  det (f (i/(2:ℝ)^n)) (f ((i+1)/(2:ℝ)^n)) / 2
def adm (a : ℝ) (f : ℝ → ℂ) := Function.Periodic f 1 ∧ ∀ x y, ‖f y-f x‖ ≤ |y-x|^a
def wins (a : ℝ) (f : ℝ → ℂ) := adm a f ∧ ∃ A : ℝ, Tendsto (area f) atTop (𝓝 A) ∧
  ∀ g, adm a g → ∃ B : ℝ, Tendsto (area g) atTop (𝓝 B) ∧ B ≤ A

/-- Construct an extremizer as a limit of finite optimal polygons. Any
choice of optimizers at the finite stages gives a maximizing limit (along
any free ultrafilter). No area comparisons between infinite curves enter
the construction of the optimizers. -/
def constructs (a : ℝ) : Prop :=
  (∀ n, ∃ v, best a n v) ∧
  ∀ V : ℕ → ℤ → ℂ, (∀ n,best a n (V n)) → ∀ U : Ultrafilter ℕ,
    (U : Filter ℕ) ≤ atTop →
    ∃ f : ℝ → ℂ, (∀ x, Tendsto (fun n => V n (node n x)) (U : Filter ℕ) (𝓝 (f x))) ∧ wins a f

/-- Each optimizer is necessarily rough at small scales. -/
theorem main : ∀ a : ℝ, 1/2<a → a<1 → constructs a ∧
    ∀ f, wins a f → ¬ ∃ L : ℝ, ∀ x y, ‖f y-f x‖ ≤ L*|y-x| := by sorry
end OMA.S_mo_310957
