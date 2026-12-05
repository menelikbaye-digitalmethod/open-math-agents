import Mathlib

/-!
The ruled-structure determination question in "Nonrigidity of flat ribbons"
(https://arxiv.org/abs/2104.12382), Definition 1 and Problem 2. The center
curve, the width, and the ruling angle are fixed. A parametrization uses the
half-ruling vector r(t) and the segment parameter s in [-1,1]. The scalar
triple product of γ', r and r' is the developability condition for the
regular ruled parametrization. Local nonplanarity is tested on all open
parameter rectangles in the interior of the strip. The center curve is
regular, with its parameter arbitrary as in the introduction.
-/

open Set

namespace OMA.S_arxiv_2104_12382

abbrev Point := Fin 3 → ℝ

def dot (v w : Point) : ℝ := ∑ i, v i * w i

def triple (u v w : Point) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

def strip (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc (-1) 1

def parametrization (γ r : ℝ → Point) (x : ℝ × ℝ) : Point := γ x.1 + x.2 • r x.1

def surface (L : ℝ) (γ r : ℝ → Point) : Set Point :=
  parametrization γ r '' strip L

noncomputable def spanSq (T r : Point) : ℝ := dot r r - dot T r ^ 2 / dot T T

noncomputable def rulingAngle (T r : Point) : ℝ :=
  Real.arccos (dot T r / (Real.sqrt (dot T T) * Real.sqrt (dot r r)))

structure IsRibbon (L w : ℝ) (γ r : ℝ → Point) : Prop where
  smooth : ContDiff ℝ ⊤ r
  embedded : InjOn (parametrization γ r) (strip L)
  compact : IsCompact (surface L γ r)
  regular : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc (-1 : ℝ) 1,
    ¬ ∃ a : ℝ, deriv γ t + s • deriv r t = a • r t
  transverse : ∀ t ∈ Icc 0 L, 0 < spanSq (deriv γ t) (r t)
  constantWidth : ∀ t ∈ Icc 0 L, spanSq (deriv γ t) (r t) = w ^ 2
  flat : ∀ t ∈ Icc 0 L, triple (deriv γ t) (r t) (deriv r t) = 0
  nonplanar : ∀ J K : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo 0 L →
    IsOpen K → K.Nonempty → K ⊆ Ioo (-1) 1 →
    ∀ n : Point, ∀ c : ℝ,
      (∀ t ∈ J, ∀ s ∈ K, dot n (parametrization γ r (t, s)) = c) → n = 0

def Determination : Prop :=
  ∀ (L w : ℝ), 0 < L → 0 < w → ∀ (γ : ℝ → Point) (α : ℝ → ℝ),
    ContDiff ℝ ⊤ γ → (∀ t ∈ Icc 0 L, deriv γ t ≠ 0) →
    (∀ t ∈ Icc 0 L, α t ∈ Ioo 0 Real.pi) →
    ∀ r₀ r₁ : ℝ → Point, IsRibbon L w γ r₀ → IsRibbon L w γ r₁ →
      (∀ t ∈ Icc 0 L, rulingAngle (deriv γ t) (r₀ t) = α t) →
      (∀ t ∈ Icc 0 L, rulingAngle (deriv γ t) (r₁ t) = α t) →
      surface L γ r₀ = surface L γ r₁

theorem main : Determination := by sorry

end OMA.S_arxiv_2104_12382
