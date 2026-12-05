import Mathlib

namespace OMA.S_mo_304145

noncomputable def fracConst (c s x : ℝ) : ℝ :=
  ∫ y : ℝ, (2*c - c - c) / |y| ^ (1 + 2*s)

/-- Source: https://mathoverflow.net/questions/304145
For two nonzero constant functions on the real line, neither is in L², yet
their symmetric-difference fractional Laplacians vanish and both integrands
in the integration-by-parts identity are integrable and have equal integrals.
This is a degenerate explicit example, not a general criterion beyond L². -/
theorem main : ∀ s : ℝ, 0 < s → s < 1 →
    ¬ MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) 2 MeasureTheory.volume ∧
    ¬ MeasureTheory.MemLp (fun _ : ℝ => (2 : ℝ)) 2 MeasureTheory.volume ∧
    MeasureTheory.Integrable (fun x => fracConst 1 s x * 2) ∧
    MeasureTheory.Integrable (fun x => fracConst 2 s x * 1) ∧
    (∫ x : ℝ, fracConst 1 s x * 2) = ∫ x : ℝ, fracConst 2 s x * 1 := by
  sorry

end OMA.S_mo_304145