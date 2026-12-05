import Mathlib

/-!
# Counting zeros of Fourier and Hankel transforms using spatial histograms

Source: https://mathoverflow.net/questions/386650 (SarthakC)

For a real even integrable function the classical Fourier transform is defined
pointwise. Count distinct angular frequencies, including zero once. On the
Hankel side the usual order-zero radial kernel is defined by its angular
integral. Use D = univ for the whole real line, or D = Ici 0 for radii.

At resolution L = K+1 sample signed masses of physical-space bins of width 1/L.
The last bin collects the tail. These masses are coefficients in the Chebyshev
basis of a finite polynomial. The test for n distinct zeros asks whether every
resolution has n uniformly separated points in one bounded frequency window
where that polynomial is within the stated integral error of zero. The test
uses only the input density and binning. It includes zeros with no sign change.
-/
section
open MeasureTheory Filter Set Polynomial

open scoped Topology

noncomputable section

namespace OMA.S_mo_386650

def bin (K : ℕ) (u : ℝ) : Fin ((K+1)^2+1) :=
  ⟨min ⌊((K:ℝ)+1)*|u|⌋₊ ((K+1)^2), Nat.lt_succ_of_le (min_le_right _ _)⟩

def snap (K : ℕ) (u : ℝ) : ℝ := ((bin K u).val:ℝ)/((K:ℝ)+1)

variable {α : Type*} [MeasurableSpace α]

def mass (μ : Measure α) (f h : α → ℝ) (K : ℕ) (j : Fin ((K+1)^2+1)) : ℝ :=
  ∫ x in {x | bin K (h x) = j}, f x ∂μ

def histogram (μ : Measure α) (f h : α → ℝ) (K : ℕ) : ℝ[X] :=
  ∑ j : Fin ((K+1)^2+1), C (mass μ f h K j) * Polynomial.Chebyshev.T ℝ (j.val:ℤ)

def error (μ : Measure α) (f h : α → ℝ) (B : ℝ) (K : ℕ) : ℝ :=
  ∫ x, |f x| * min 2 (|B| * abs (snap K (h x) - |h x|)) ∂μ

end OMA.S_mo_386650
end

section
noncomputable section

open MeasureTheory Set

namespace OMA.S_mo_386650

def besselZero (u : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi, Real.cos (u * Real.cos θ)

def radialDomain : Measure ℝ := volume.restrict (Ioi 0)

def angleDomain : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))

def radialWeight (f : ℝ → ℝ) (z : ℝ × ℝ) := (z.1*f z.1)/(2*Real.pi)

def radialProjection (z : ℝ × ℝ) := z.1 * Real.cos z.2

instance : IsFiniteMeasure angleDomain := by
  unfold angleDomain
  infer_instance

instance : SFinite radialDomain := by
  unfold radialDomain
  infer_instance

end OMA.S_mo_386650
end

section
noncomputable section

open Filter Set Topology

namespace OMA.S_mo_386650

def polynomialTest (n : ℕ) (D : Set ℝ) (P : ℕ → ℝ → ℝ) (E : ℝ → ℕ → ℝ) : Prop :=
  ∃ B : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, ∃ y : Fin n → ℝ,
    (∀ i, y i ∈ D ∧ |y i| ≤ (B:ℝ) ∧ |P K (y i)| ≤ E (B:ℝ) K) ∧
    ∀ i j, i ≠ j → δ ≤ |y i-y j|

end OMA.S_mo_386650
end

section
open MeasureTheory Filter Set Polynomial

open scoped Topology

noncomputable section

namespace OMA.S_mo_386650

def histogramTest {α : Type*} [MeasurableSpace α] (μ : Measure α) (f h : α → ℝ) (n : ℕ)
    (D : Set ℝ) : Prop :=
  polynomialTest n D (fun K t => (histogram μ f h K).eval (Real.cos (t/((K:ℝ)+1)))) (error μ f h)

def fourierPart : Prop :=
  ∀ (f : ℝ → ℝ), Integrable f → (∀ x, f (-x) = f x) → ∀ (n : ℕ) (D : Set ℝ), IsClosed D →
    ((∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i, x i ∈ D ∧
      (∫ u : ℝ, Complex.exp (((-(x i*u) : ℝ) : ℂ) * Complex.I) * (f u : ℂ)) = 0) ↔
      histogramTest volume f id n D)

def hankelPart : Prop :=
  ∀ (f : ℝ → ℝ), IntegrableOn (fun r => r*f r) (Ioi 0) → ∀ (n : ℕ) (D : Set ℝ), IsClosed D →
    ((∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i, x i ∈ D ∧
      (∫ r in Ioi (0:ℝ), r*f r*besselZero (x i*r)) = 0) ↔
      histogramTest (radialDomain.prod angleDomain) (radialWeight f) radialProjection n D)

end OMA.S_mo_386650
end

namespace OMA.S_mo_386650

theorem main : fourierPart ∧ hankelPart := by
  sorry

end OMA.S_mo_386650
