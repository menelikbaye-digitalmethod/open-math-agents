import Mathlib
/-! # Explicit expression of WZ term for orthogonal groups
https://mathoverflow.net/questions/137590

The pullback of the trace of the cubed Maurer–Cartan form is written in
coordinates `(t,x,y)`. Integrating its coefficient in the interval direction
gives a primitive of the form `H dx ∧ dy`. The boundary orientation is top
minus bottom, with the circle direction followed by the interval direction
on the lateral face. -/
namespace OMA.S_mo_137590
open MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise
abbrev P := ℝ × ℝ
abbrev V := ℝ × P
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def disk : Set P := {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}
def J (p q : ℕ) : M (p+q) := Matrix.diagonal (fun i => if i.val < p then 1 else -1)
noncomputable def coeff {n} (u : V → M n) (s : V) : ℝ :=
  let A := fun v => (u s)⁻¹ * (fderiv ℝ u s v)
  let a := A (1,0,0); let b := A (0,1,0); let c := A (0,0,1)
  Matrix.trace (a*b*c + b*c*a + c*a*b - a*c*b - b*a*c - c*b*a)
noncomputable def H {n} (u : V → M n) (t : ℝ) (z : P) := ∫ r in (0:ℝ)..t, coeff u (r,z)
noncomputable def F {n} (u : V → M n) (s v w : V) := H u s.1 s.2 * (v.2.1*w.2.2-v.2.2*w.2.1)
noncomputable def circle (a : ℝ) : P := (Real.cos a, Real.sin a)
theorem main : ∀ (p q : ℕ) (u : V → M (p+q)), ContDiff ℝ ⊤ u →
  (∀ s, (u s).transpose * J p q * u s = J p q ∧ (u s).det = 1) →
  Continuous (fun s : V => H u s.1 s.2) ∧
  (∀ t z, HasDerivAt (fun r => H u r z) (coeff u (t,z)) t) ∧
  (∫ z in disk, ∫ r in (0:ℝ)..1, coeff u (r,z)) =
    (∫ z in disk, F u (1,z) (0,1,0) (0,0,1)) - (∫ z in disk, F u (0,z) (0,1,0) (0,0,1)) +
    ∫ a in (0:ℝ)..2*Real.pi, ∫ t in (0:ℝ)..1, F u (t,circle a) (0,-Real.sin a,Real.cos a) (1,0,0) := by sorry
end OMA.S_mo_137590
