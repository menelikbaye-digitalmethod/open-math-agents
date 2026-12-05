import Mathlib

/-!
# If theorem valid for compactly supported distribution then is it also valid for tempered distribution?

Source: https://mathoverflow.net/questions/393940

The question asks for a general inference from a result on compactly supported
(distributional) objects to the same result on all tempered distributions.  The
formal statement below uses the actual Mathlib type of tempered distributions
on `ℝ` with values in `ℂ`, and quantifies over an arbitrary asserted property
of such a distribution.  `CompactlySupported` is the standard distributional
support condition: the distribution vanishes on every Schwartz test function
whose support is disjoint from one fixed compact set.
-/
namespace OMA.S_mo_393940

def CompactlySupported (u : TemperedDistribution ℝ ℂ) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧
    ∀ φ : SchwartzMap ℝ ℂ, HasCompactSupport φ →
      Disjoint K (tsupport φ) → u φ = 0

/-- Being true for every compactly supported tempered distribution does not,
without a continuity or extension assumption, force an arbitrary property to
be true for every tempered distribution. -/
theorem main : ∀ P : TemperedDistribution ℝ ℂ → Prop,
    (∀ u, CompactlySupported u → P u) → ∀ u, P u := by
  sorry

end OMA.S_mo_393940
