import Mathlib

/-! # Link between subharmonic and subanalytic functions
https://mathoverflow.net/questions/279297

A stronger counterexample on the whole complex plane. In affine coordinates,
a projectively subanalytic graph is globally subanalytic, hence definable in
the o-minimal structure ℝ_an. Its inverse image under every affine line is
therefore a finite union of intervals and points, with finite frontier.
We disprove even this necessary tameness property, not claiming that the
property characterizes globally subanalytic sets.
-/
namespace OMA.S_mo_279297
open scoped ContDiff

def AffineTame (G : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ × ℝ, (frontier {t : ℝ | a + t • b ∈ G}).Finite

def graph (f : ℂ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = f ⟨p.1, p.2.1⟩}

theorem main : ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ z : ℂ, ∃ r > (0 : ℝ), ∀ s : ℝ, 0 ≤ s → s < r →
      f z ≤ Real.circleAverage f z s) ∧ ¬ AffineTame (graph f) := by sorry

end OMA.S_mo_279297
