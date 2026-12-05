import Mathlib

/-!
# MathOverflow 383425: Restricted Perron-Bremermann envelopes

Source: https://mathoverflow.net/questions/383425
-- Credit: @max-otc

Let `Ω` be a (strictly pseudoconvex) domain in `ℂ^n` and let `φ : Ω → (-∞, ∞]` be upper
semicontinuous (`φ = φ*`; the value `-∞` is allowed). Put
`V(z) = sup { u(z) : u ∈ PSH(Ω), u ≤ φ, sup_Ω u < +∞ }`.
The question asks whether `V` is always upper semicontinuous (and hence plurisubharmonic).
`main` states this claim (the asker's conjecture), for every `n`, every strictly pseudoconvex
domain `Ω ⊆ ℂ^n` and every upper semicontinuous `φ`.

Conventions:
* `ℂ^n` is `EuclideanSpace ℂ (Fin n)`; functions take values in `EReal`.
* A strictly pseudoconvex domain is a bounded, open, connected set `Ω = {ρ < 0}` with `ρ` of
  class `C²`, `dρ ≠ 0` on `∂Ω`, and positive definite Levi form on the complex tangent space
  at each boundary point. The Levi form of `ρ` at `z` on `w` is
  `(1/4) (D²ρ(w,w) + D²ρ(iw,iw))`; the positive factor `1/4` is dropped.
  The complex tangent condition is `dρ(w) = 0` and `dρ(iw) = 0`.
* `u ∈ PSH(Ω)`: `u` never takes the value `+∞` on `Ω`, is upper semicontinuous on `Ω`, and
  satisfies the sub-mean-value inequality on every closed complex disc
  `{z + t w : |t| ≤ 1} ⊆ Ω`. The circle mean is computed as (integral of positive part) minus
  (integral of negative part), using lower Lebesgue integrals in `ℝ≥0∞`.
* `φ` is upper semicontinuous on `Ω` (this is `φ = φ*`).
* Boundedness above of `u` means `∃ M : ℝ, ∀ z ∈ Ω, u z ≤ M`.
-/

namespace OMA.S_mo_383425

open MeasureTheory

/-- Complex Euclidean space `ℂ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Strictly pseudoconvex domain in `ℂ^n`: bounded, open, connected, `C²` defining function
with nonvanishing gradient on the boundary and positive definite Levi form on the complex
tangent space at boundary points. -/
def IsStrictlyPseudoconvexDomain {n : ℕ} (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ ρ : E n → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {z | ρ z < 0} ∧
      (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
      ∀ z ∈ frontier Ω, ∀ w : E n, w ≠ 0 →
        fderiv ℝ ρ z w = 0 → fderiv ℝ ρ z (Complex.I • w) = 0 →
          0 < iteratedFDeriv ℝ 2 ρ z ![w, w] + iteratedFDeriv ℝ 2 ρ z ![Complex.I • w, Complex.I • w]

/-- Mean over the unit circle `(1/2π) ∫_0^{2π} f(θ) dθ` of an `EReal`-valued function,
as (mean of positive part) − (mean of negative part). -/
noncomputable def circleMean (f : ℝ → EReal) : EReal :=
  (((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (f θ) 0).toENNReal) /
      ENNReal.ofReal (2 * Real.pi) : ENNReal) : EReal) -
  (((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-f θ) 0).toENNReal) /
      ENNReal.ofReal (2 * Real.pi) : ENNReal) : EReal)

/-- Plurisubharmonic functions on `Ω ⊆ ℂ^n` (values in `[-∞, ∞)`). -/
def IsPSH {n : ℕ} (Ω : Set (E n)) (u : E n → EReal) : Prop :=
  (∀ z ∈ Ω, u z ≠ ⊤) ∧ UpperSemicontinuousOn u Ω ∧
    ∀ z ∈ Ω, ∀ w : E n, (∀ t : ℂ, ‖t‖ ≤ 1 → z + t • w ∈ Ω) →
      u z ≤ circleMean (fun θ : ℝ => u (z + Complex.exp ((θ : ℂ) * Complex.I) • w))

/-- The restricted envelope `V(z) = sup { u(z) : u ∈ PSH(Ω), u ≤ φ, sup_Ω u < +∞ }`. -/
noncomputable def V {n : ℕ} (Ω : Set (E n)) (φ : E n → EReal) (z : E n) : EReal :=
  sSup {x : EReal | ∃ u : E n → EReal, IsPSH Ω u ∧ (∀ y ∈ Ω, u y ≤ φ y) ∧
    (∃ M : ℝ, ∀ y ∈ Ω, u y ≤ (M : EReal)) ∧ x = u z}

/-- The asker's question, as a claim: the restricted envelope `V` is always upper
semicontinuous on `Ω`. -/
theorem main : ∀ (n : ℕ) (Ω : Set (E n)) (φ : E n → EReal),
    IsStrictlyPseudoconvexDomain Ω → UpperSemicontinuousOn φ Ω →
      UpperSemicontinuousOn (V Ω φ) Ω := by
  sorry

end OMA.S_mo_383425
