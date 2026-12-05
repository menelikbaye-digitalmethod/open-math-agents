import Mathlib

/-!
# Distributional kernel for the phase-space diagonal pairing
Guido Li asks for an explicit integral kernel on eight-dimensional phase space.
The position y in the cross-ambiguity transform ranges over ℝ⁴, while the
diagonal parameter ranges over ℝ². The natural distribution is complex-valued.
Source: https://mathoverflow.net/questions/426376
-/
open MeasureTheory FourierTransform SchwartzMap
noncomputable section
namespace OMA.S_mo_426376
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev W := WithLp 2 (E × E)
abbrev Phase := W × W
def diag (t : E) : W := WithLp.toLp 2 (t,t)
def anti (s : E) : W := WithLp.toLp 2 (s,-s)
def ambiguity (f g : 𝓢(W,ℂ)) (p : Phase) : ℂ :=
  𝓕⁻ (fun y : W => f (y+(2:ℝ)⁻¹ • p.2) * star (g (y-(2:ℝ)⁻¹ • p.2))) p.1

theorem main : (∃ G : 𝓢(Phase,ℂ) →L[ℂ] ℂ, ∀ Φ : 𝓢(Phase,ℂ),
      G Φ = ∫ s : E, Φ (anti s,0)) ∧
    ∀ f g : 𝓢(W,ℂ), (∫ s : E, ambiguity f g (anti s,0)) =
      ∫ t : E, f (diag t) * star (g (diag t)) := by
  sorry

end OMA.S_mo_426376
