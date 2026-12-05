import Mathlib
/-!
# Conditions for which level sets are diffeomorphic to one another
Source: https://mathoverflow.net/questions/376888
Credit: @Aryan-Poonacha
The source asks: Suppose that the level set π⁻¹(0) is compact. Can I conclude that
the level sets π⁻¹(c) are diffeomorphic for all c ≥ 0?
This is a counterexample in dimension one, with the absolute value of the ordinary
derivative as gradient norm. Smooth maps of subsets admit local smooth extensions.
The follow-up asks for additional sufficient conditions. I leave it open here.
There was no accepted answer on 2026-11-29 UTC. A comment suggests the norm.
This submission independently gives a smooth rational function with two nonempty
regular levels of different cardinalities.
-/
open MeasureTheory
namespace OMA.S_mo_376888

def smoothOnSubset (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ F : ℝ → ℝ,
    (∀ n : ℕ, ContDiffOn ℝ n F U) ∧ Set.EqOn F f (U ∩ s)

def diffeomorphic (s t : Set ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, Set.MapsTo f s t ∧ Set.MapsTo g t s ∧
    smoothOnSubset s f ∧ smoothOnSubset t g ∧ Set.LeftInvOn g f s ∧ Set.LeftInvOn f g t

theorem main : ∃ p : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K p) ∧
    (∀ᵐ x ∂volume, 0 < |deriv p x|) ∧ IsCompact (p ⁻¹' {0}) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ¬ diffeomorphic (p ⁻¹' {0}) (p ⁻¹' {c}) := by
  sorry

end OMA.S_mo_376888
