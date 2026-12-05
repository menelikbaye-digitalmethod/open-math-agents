import Mathlib

/-!
# Microlocalisation of a Lagrangian state

Source: https://mathoverflow.net/questions/462200 (Adrien Boulanger, 15 January 2024).
Credit: @MattGaiser

We use the phases exactly as printed in the question: the state has phase pi*g/h,
while the wave packet has phase 2*pi*p*y/h. The packet normalization is
(2/h)^(1/4), implemented as two square roots, so its L2 norm is one for h > 0.
The quantity `dsq` is the infimum of the squared Euclidean distance to the full
graph of the derivative of g, hence equals the square of the distance in the
question. The complex Lebesgue integral is the L2 inner product with the usual
conjugation on the packet. We quantify over every smooth exponentially decaying
real f and real polynomial g, with a decaying envelope and positive constants
independent of q, p and 0 < h ≤ 1. This is the global pointwise estimate asked
in the question, retaining its printed phases and its graph of g'.
-/

noncomputable section

namespace OMA.S_mo_462200

def decay (f : ℝ → ℝ) : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, |f x| ≤ A * Real.exp (-a * |x|)

def dsq (g : Polynomial ℝ) (q p : ℝ) : ℝ :=
  sInf (Set.range fun x : ℝ => (q-x)^2 + (p - g.derivative.eval x)^2)

def coeff (h : ℝ) : ℝ := Real.sqrt (Real.sqrt (2/h))

def packet (q p h y : ℝ) : ℂ :=
  (coeff h : ℂ) * Complex.exp (2 * Complex.I * Real.pi * p * y / h) *
    Complex.exp ((-Real.pi * (y-q)^2 / h : ℝ) : ℂ)

def state (f : ℝ → ℝ) (g : Polynomial ℝ) (h y : ℝ) : ℂ :=
  (f y : ℂ) * Complex.exp (Complex.I * Real.pi * g.eval y / h)

def overlap (f : ℝ → ℝ) (g : Polynomial ℝ) (q p h : ℝ) : ℂ :=
  ∫ y : ℝ, star (packet q p h y) * state f g h y

theorem main : ∀ (f : ℝ → ℝ) (g : Polynomial ℝ),
    ContDiff ℝ ⊤ f → decay f →
    ∃ (F : ℝ → ℝ) (C₁ C₂ : ℝ), decay F ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ q p h : ℝ, 0 < h → h ≤ 1 →
        ‖overlap f g q p h‖ ≤ F q / h ^ C₁ * Real.exp (-C₂ * dsq g q p / h) := by
  sorry


end OMA.S_mo_462200
