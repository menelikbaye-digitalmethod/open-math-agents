import Mathlib

/-! A certified disk Fourier transform for complex pupils.
Question by Andrei MF, https://mathoverflow.net/questions/147288 (CC BY-SA 3.0).
Formalization by @thomasharvey94. The established quadrature/NUFFT method is
described by A. H. Barnett, https://arxiv.org/abs/2010.05978.

The cell measures sum to the actual area measure on the unit disk. Each
representative has a cell-radius bound, a complex pupil estimate and an error
bound for that estimate throughout its cell. The last tolerance is the absolute
error in evaluating the finite exponential sum at a specified target. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace OMA.S_mo_147288

abbrev Point := EuclideanSpace ℝ (Fin 2)
def cis (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)
def wave (k x : Point) : ℂ := cis (2 * Real.pi * inner ℝ k x)
def diskArea : Measure Point := volume.restrict (Metric.closedBall 0 1)
def field (f : Point → ℂ) (k : Point) : ℂ := ∫ x, f x * wave k x ∂diskArea
def rule {n : ℕ} (cells : Fin n → Measure Point) (nodes : Fin n → Point)
    (samples : Fin n → ℂ) (k : Point) : ℂ :=
  ∑ i, (cells i).real univ • (samples i * wave k (nodes i))



theorem main : ∀ {n : ℕ} (cells : Fin n → Measure Point) [∀ i, IsFiniteMeasure (cells i)]
    (nodes : Fin n → Point) (samples : Fin n → ℂ) (radius err : Fin n → ℝ)
    (f : Point → ℂ) (k : Point) (value : ℂ) (tolerance : ℝ)
    (hcover : diskArea = ∑ i, cells i)
    (hint : ∀ i, Integrable (fun x => f x * wave k x) (cells i))
    (hdata : ∀ i, ∀ᵐ x ∂cells i, ‖x - nodes i‖ ≤ radius i ∧ ‖f x - samples i‖ ≤ err i)
    (hcompute : ‖rule cells nodes samples k - value‖ ≤ tolerance),
    ‖field f k - value‖ ≤
      (∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real univ) + tolerance := by
  sorry

end OMA.S_mo_147288
