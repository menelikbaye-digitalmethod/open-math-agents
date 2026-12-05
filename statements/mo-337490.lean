import Mathlib

/-!
Source: https://mathoverflow.net/questions/337490

Do any of the low/high-frequency L^∞ estimates
  ‖f(u)_low‖_∞ ≲ ‖v‖_∞  or  ‖f(u)_high‖_∞ ≲ ‖v‖_∞
hold for every Lipschitz f : ℝ → ℝ with f(0) = 0 and u ∈ H^s(ℝ) ∩ L^∞(ℝ)
with s ∈ [0, 1/2], threshold frequency ξ₀ > 0, and v ∈ {u_low, u_high, u}?
-/

namespace OMA.S_mo_337490

open MeasureTheory

open scoped NNReal

noncomputable def toL2 (g : ℝ → ℝ) : Lp (α := ℝ) ℂ 2 :=
  by classical exact
    if hg : MemLp g 2 volume then
      Complex.ofRealCLM.compLp (hg.toLp g)
    else 0

noncomputable def freqProj (S : Set ℝ) (hS : MeasurableSet S) (F : Lp (α := ℝ) ℂ 2) :
    Lp (α := ℝ) ℂ 2 :=
  let Fhat : Lp (α := ℝ) ℂ 2 := Lp.fourierTransformₗᵢ ℝ ℂ F
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (((Lp.memLp Fhat).indicator hS).toLp (S.indicator (Fhat : ℝ → ℂ)))

noncomputable def lowFreq (ξ₀ : ℝ) (g : ℝ → ℝ) : ℝ → ℂ :=
  (freqProj {ξ : ℝ | |ξ| < ξ₀}
    (measurableSet_lt continuous_abs.measurable measurable_const) (toL2 g) : Lp (α := ℝ) ℂ 2)

noncomputable def highFreq (ξ₀ : ℝ) (g : ℝ → ℝ) : ℝ → ℂ :=
  (freqProj {ξ : ℝ | ξ₀ ≤ |ξ|}
    (measurableSet_le measurable_const continuous_abs.measurable) (toL2 g) : Lp (α := ℝ) ℂ 2)

def InHs (s : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 volume ∧
    Integrable (fun ξ : ℝ =>
      (1 + |ξ| ^ 2) ^ s * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (toL2 u) : ℝ → ℂ) ξ‖ ^ 2) volume

def HoldsEstimate (s : ℝ)
    (lhs : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℂ)
    (rhs : (ℝ → ℝ) → ℝ → ℂ) : Prop :=
  ∀ (f : ℝ → ℝ), (∃ K : ℝ≥0, LipschitzWith K f) → f 0 = 0 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ → ℝ), InHs s u → MemLp u ⊤ volume →
        eLpNorm (lhs f u) ⊤ volume ≤ ENNReal.ofReal C * eLpNorm (rhs u) ⊤ volume

theorem main :
    ∃ (s : ℝ), s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    ∃ (ξ₀ : ℝ), 0 < ξ₀ ∧
      (HoldsEstimate s (fun f u => lowFreq ξ₀ (f ∘ u)) (lowFreq ξ₀) ∨
       HoldsEstimate s (fun f u => highFreq ξ₀ (f ∘ u)) (lowFreq ξ₀) ∨
       HoldsEstimate s (fun f u => lowFreq ξ₀ (f ∘ u)) (highFreq ξ₀) ∨
       HoldsEstimate s (fun f u => highFreq ξ₀ (f ∘ u)) (highFreq ξ₀) ∨
       HoldsEstimate s (fun f u => lowFreq ξ₀ (f ∘ u)) (fun u x => (u x : ℂ)) ∨
       HoldsEstimate s (fun f u => highFreq ξ₀ (f ∘ u)) (fun u x => (u x : ℂ))) := by
  sorry

end OMA.S_mo_337490
