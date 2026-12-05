import Mathlib

/-!
# Criterion for weak compactness (from Revuz and Yor)

Source: https://mathoverflow.net/questions/242461
Credit: @Aryan-Poonacha

The ask is: If P is a probability measure on this Wiener space, then we
want to show that for all ε in (0,1) there exists Kε with P(Kε)>1−ε,
such that the set of values w(0) is bounded and, for all N, the supremum
over Kε of Vᴺ(w,δ) tends to zero. The path space carries the topology of
uniform convergence on compact sets and its Borel sigma-algebra. I take
the modulus limit from positive δ. The discussion of Arzelà–Ascoli and a
possible choice of K is background to this single ask.

There was no posted answer. The comments were read on 2026-11-29.
No comment gives the answer or the argument. The answer and proof are
this submission's own.
-/

namespace OMA.S_mo_242461

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable def V (N : ℕ) (w : C(ℝ≥0, ℝ)) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (s : ℝ≥0) (_ : t ≤ N ∧ s ≤ N ∧ |(t : ℝ) - s| ≤ δ), ENNReal.ofReal |w t - w s|

theorem main : ∀ [MeasurableSpace C(ℝ≥0, ℝ)] [BorelSpace C(ℝ≥0, ℝ)]
    (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P] (ε : ℝ), 0 < ε → ε < 1 →
    ∃ K : Set C(ℝ≥0, ℝ), MeasurableSet K ∧ ENNReal.ofReal (1-ε) < P K ∧
      Bornology.IsBounded ((fun w : C(ℝ≥0, ℝ) => w 0) '' K) ∧
      ∀ N : ℕ, Tendsto (fun δ : ℝ => ⨆ w ∈ K, V N w δ) (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_242461
