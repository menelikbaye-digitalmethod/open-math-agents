import Mathlib

open scoped ContDiff

namespace OMA.S_arxiv_2603_18808

abbrev Base := Fin 4 → ℝ
/-- Coefficients on the ordered pairs 01, 02, 03, 12, 13, 23. -/
abbrev Form (K : Type) := Fin 6 → K

def pf {K : Type} [CommRing K] (w : Form K) := w 0*w 5 - w 1*w 4 + w 2*w 3

noncomputable def partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Base → F) (p : Base) (i : Fin 4) :=
  deriv (fun t : ℝ => f (p + t • Pi.single i 1)) 0

/-- Exterior derivative of a base curvature form in a commuting Reeb chart. -/
def closedAt (w : Base → Form ℝ) (p : Base) : Prop :=
  let d := fun i j => partialD (fun x => w x j) p i
  d 0 3 - d 1 1 + d 2 0 = 0 ∧ d 0 4 - d 1 2 + d 3 0 = 0 ∧
  d 0 5 - d 2 2 + d 3 1 = 0 ∧ d 1 5 - d 2 4 + d 3 3 = 0

def fatAt (a b : Form ℝ) := ∀ h k : ℝ, h ≠ 0 ∨ k ≠ 0 →
  pf (fun j => h*a j+k*b j) ≠ 0

/-- One of the conjugate characteristic roots of the real Levi pencil. -/
noncomputable def root (a b : Form ℝ) : ℂ :=
  let m := pf (a+b)-pf a-pf b
  ((-(m : ℂ)) + Complex.I * Real.sqrt (4*pf a*pf b-m^2)) / (2*((pf b : ℝ) : ℂ))

/-- The complex characteristic system has constant Pfaff class three exactly
when dτ ∧ (a+τb) vanishes. This condition is unchanged by conjugation. -/
def contactAt (a b : Base → Form ℝ) (p : Base) : Prop :=
  let τ := fun x => root (a x) (b x)
  let d := partialD τ p
  let w := fun (j : Fin 6) => (a p j : ℂ) + τ p * (b p j : ℂ)
  d 0*w 3 - d 1*w 1 + d 2*w 0 = 0 ∧ d 0*w 4 - d 1*w 2 + d 3*w 0 = 0 ∧
  d 0*w 5 - d 2*w 2 + d 3*w 1 = 0 ∧ d 1*w 5 - d 2*w 4 + d 3*w 3 = 0

/-- Local Reeb quotients have two smooth closed real curvature forms.
Every such pair has local primitives on the four-dimensional base. -/
theorem main : ∀ (U : Set Base) (p : Base) (a b : Base → Form ℝ),
    IsOpen U → p ∈ U → ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
    (∀ x ∈ U, closedAt a x ∧ closedAt b x ∧ fatAt (a x) (b x)) →
    ∃ V : Set Base, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∀ x ∈ V, contactAt a b x := by
  sorry

end OMA.S_arxiv_2603_18808
