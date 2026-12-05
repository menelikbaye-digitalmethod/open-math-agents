import Mathlib

/-!
# Mean first return of particles rotating at independent uniform speeds

Source: https://mathoverflow.net/questions/177263 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

One turn has length one and time is rescaled so the absolute speeds are
independent uniforms on [0,1]. Reflection in individual coordinates leaves
the target unchanged. The particles start at its center. For widths below
one half a re-entry after the first joint exit is exactly an encounter with
a nonzero integer translate of the cube. This uses the first-exit convention
raised in the original discussion. The mean is written as the integral of its
survival probability and may be infinite. The task is to give an order of
growth in the target width, including dimensions with infinite mean. The
source also asks whether the numerical exponential behavior is supported.
-/

namespace OMA.S_mo_177263
open Set MeasureTheory
open scoped ENNReal

abbrev Speeds (n : ℕ) := Fin n → ℝ
def cube (n : ℕ) : Set (Speeds n) := Icc 0 1
def Returned {n : ℕ} (v : Speeds n) (δ T : ℝ) : Prop :=
  ∃ s ∈ Icc 0 T, ∃ m : Fin n → ℤ, m ≠ 0 ∧ ∀ i, |s*v i - m i| ≤ δ
noncomputable def tail (n : ℕ) (δ T : ℝ) : ℝ≥0∞ :=
  volume (cube n \ {v | Returned v δ T})
noncomputable def mean (n : ℕ) (δ : ℝ) : ℝ≥0∞ := ∫⁻ T in Ioi (0:ℝ), tail n δ T

theorem main : ∀ n : ℕ, 0 < n →
    (∃ h > (0:ℝ), ∀ δ ∈ Ioo 0 h, mean n δ = ⊤) ∨
    (∃ p : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ h > (0:ℝ), ∀ δ ∈ Ioo 0 h,
      ENNReal.ofReal (c / δ^p) ≤ mean n δ ∧ mean n δ ≤ ENNReal.ofReal (C / δ^p)) := by
  sorry
end OMA.S_mo_177263
