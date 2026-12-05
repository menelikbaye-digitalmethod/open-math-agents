import Mathlib

/-!
# Dual of the Orlicz space L^Φ, Φ(t) = e^{|t|} - 1, on [0,1]

Source: https://mathoverflow.net/questions/477970
-- Credit: @max-otc

The asker hoped that on a finite measure space, for the non-Δ₂ Young function
Φ(t) = e^{|t|} - 1, the dual (L^Φ(μ))* equals L^Ψ(μ), so that the singular term
∫ f dν₁ would not appear. The answer shows this is NOT true. The claim stated here is the
asker's hoped-for identification (L^Φ)* = L^Ψ, with Ψ(t) = |t| log⁺|t|.

Conventions: μ is Lebesgue measure on [0,1] (`volume.restrict (Set.Icc 0 1)`);
elements of L^Φ are a.e.-classes of real functions `ℝ →ₘ[μ] ℝ`. The Luxembourg norm is
`N f = inf {k > 0 | ∫ Φ(f/k) dμ ≤ 1}`; `f ∈ L^Φ` iff that set is nonempty. A linear functional
is bounded on L^Φ if `|φ f| ≤ C * N f` for all `f ∈ L^Φ`. The claim: every such bounded
functional is integration against some `g ∈ L^Ψ` (here `∫ Ψ(g) dμ < ∞`; Ψ is Δ₂, so this is
membership in L^Ψ).
-/

namespace OMA.S_mo_477970

open MeasureTheory

/-- The measure: Lebesgue measure on `[0,1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The Young function `Φ(t) = e^{|t|} - 1`. -/
noncomputable def Φ (t : ℝ) : ℝ := Real.exp |t| - 1

/-- The function `Ψ(t) = |t| log⁺ |t|`. -/
noncomputable def Ψ (t : ℝ) : ℝ := |t| * max 0 (Real.log |t|)

/-- The set of admissible scalings for the Luxembourg norm. -/
def lux (f : ℝ →ₘ[μ] ℝ) : Set ℝ :=
  {k : ℝ | 0 < k ∧ ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ ≤ 1}

/-- The Luxembourg norm. -/
noncomputable def lnorm (f : ℝ →ₘ[μ] ℝ) : ℝ := sInf (lux f)

theorem main :
    ∀ φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ,
      (∃ C : ℝ, ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ C * lnorm f) →
      ∃ g : ℝ →ₘ[μ] ℝ,
        ∫⁻ x, ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) ∂μ < ⊤ ∧
        ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty →
          φ f = ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ := by
  sorry

end OMA.S_mo_477970
