import Mathlib
/-! # Extension of holomorphic maps to smooth families
https://mathoverflow.net/questions/346559

Holomorphic period maps over the parameter disk: (z,w) ↦ (z+1,rot(t)w)
and (z,w) ↦ (z+i,w). The disk radius is exp(-π Im(t) Re(z)), so the
two periods preserve the domain. Multiplying w by exp(-π i t Re(z))
gives a global smooth product trivialization over the square elliptic curve.
Boundedness on a fiber follows from compactness of the descended disk bundle.
-/
namespace OMA.S_mo_346559
open scoped ContDiff
abbrev P := ℂ × ℂ
noncomputable def radius (t z : ℂ) := Real.exp (-Real.pi * t.im * z.re)
def closedFiber (t : ℂ) : Set P := {p | ‖p.2‖ ≤ radius t p.1}
def interiorFiber (t : ℂ) : Set P := {p | ‖p.2‖ < radius t p.1}
noncomputable def rot (t : ℂ) := Complex.exp (Real.pi * t * Complex.I)
def descends (t : ℂ) (g : P → ℂ) : Prop := ∀ z w : ℂ, ‖w‖ ≤ radius t z →
 g (z+1,rot t*w) = g (z,w) ∧ g (z+Complex.I,w) = g (z,w)
def total : Set (ℂ × P) := {q | q.1 ∈ Metric.ball 0 1 ∧ q.2 ∈ closedFiber q.1}
theorem main : ∀ f : P → ℂ, descends 0 f → ContDiffOn ℝ ∞ f (closedFiber 0) → DifferentiableOn ℂ f (interiorFiber 0) →
 ∃ F : ℂ × P → ℂ, ContDiffOn ℝ ∞ F total ∧
 (∀ p ∈ closedFiber 0, F (0,p) = f p) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
 descends t (fun p => F (t,p)) ∧ DifferentiableOn ℂ (fun p => F (t,p)) (interiorFiber t) ∧ Bornology.IsBounded ((fun p => F (t,p)) '' closedFiber t) := by sorry
end OMA.S_mo_346559
