import OMAStatements.S_mse_922134
import Mathlib

/-!
The upstream sequence enumerates distinct imaginary parts. The first hypothesis
is the zero-density input. By monotone inversion and Riemann–von Mangoldt it
is equivalent to density one for simple critical-line zeros. At a height with
exactly one zero counted with multiplicity, functional-equation symmetry
forces that zero onto the critical line. At any other height of total
multiplicity m, its contribution m is bounded by 2(m-1).

The second hypothesis concerns only the real Gamma function and follows from
Stirling's formula. The shift by two keeps the scale positive for every
natural index, including zero, and preserves its leading asymptotic.

Source: https://math.stackexchange.com/questions/922134
-/

namespace OMA.R_mse_922134_R1

open Filter Topology

/-- The ordered distinct heights have the classical inverse counting scale. -/
def H1 : Prop :=
  let scale := fun n : ℕ => ((n : ℝ) + 2) / Real.log ((n : ℝ) + 2)
  ∀ γ : ℕ → ℝ, OMA.S_mse_922134.IsZetaZeroOrdinates γ →
    Tendsto (fun n => γ n / (2 * Real.pi * scale n)) atTop (𝓝 1)

/-- Stirling's formula places the Gamma-based index on the inverse scale. -/
def H2 : Prop :=
  let scale := fun n : ℕ => ((n : ℝ) + 2) / Real.log ((n : ℝ) + 2)
  let index := fun x : ℝ => ⌊Real.log (Real.Gamma x)⌋₊
  Tendsto index atTop atTop ∧
    Tendsto (fun x : ℝ => scale (index x) / x) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_mse_922134.main := by
  intro heights hindex γ hγ
  let scale := fun n : ℕ => ((n : ℝ) + 2) / Real.log ((n : ℝ) + 2)
  let index := fun x : ℝ => ⌊Real.log (Real.Gamma x)⌋₊
  obtain ⟨hlarge, hscale⟩ := hindex
  have hheight : Tendsto (fun x : ℝ =>
      γ (index x) / (2 * Real.pi * scale (index x))) atTop (𝓝 1) :=
    (heights γ hγ).comp hlarge
  have hproduct := hheight.mul hscale
  rw [one_mul] at hproduct
  refine hproduct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change γ (index x) / (2 * Real.pi * scale (index x)) * (scale (index x) / x) =
    γ (index x) / (2 * Real.pi * x)
  have hn : 0 ≤ (index x : ℝ) := Nat.cast_nonneg _
  have hlog : 0 < Real.log ((index x : ℝ) + 2) := Real.log_pos (by linarith)
  have hs : 0 < scale (index x) := div_pos (by linarith) hlog
  field_simp [ne_of_gt hx, ne_of_gt hs, Real.pi_ne_zero] <;> ring

end OMA.R_mse_922134_R1
