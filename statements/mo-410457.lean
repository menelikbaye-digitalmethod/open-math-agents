import Mathlib

/-!
# Worst sources for entropy-constrained scalar quantization with finitely many levels

Source: https://mathoverflow.net/questions/410457
Credit: @qma951654-ctrl
Cross-post: https://cstheory.stackexchange.com/questions/50804

The source asks for the maximizing set, as a function of the positive capacity k
and the entropy cap H. The proposed answer is a set of distributions described by
the masses of atom-free threshold cuts. A tie may be assigned to either closest
level by a deterministic measurable rule. Squared-error optimization uses an
infimum, which also defines the value if a minimum has not been established.
-/

namespace OMA.S_mo_410457

open MeasureTheory ProbabilityTheory

/-- The class of Borel probability distributions having finite second moment and variance one. -/
def unitSource (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ MemLp (id : ℝ → ℝ) 2 μ ∧ variance id μ = 1

/-- Shannon entropy in bits of the reconstruction under the actual tie assignment.
Mathlib's negative product of p and its logarithm takes the value zero at p=0. -/
noncomputable def outputEntropy (μ : Measure ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : ℝ :=
  (∑ u ∈ Q, Real.negMulLog (μ.real {x | r x = u})) / Real.log 2

/-- Nonempty codebook and a measurable nearest-codeword selector. -/
def admissible (μ : Measure ℝ) (k : ℕ) (H : ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : Prop :=
  Q.Nonempty ∧ Q.card ≤ k ∧ Measurable r ∧ (∀ x, r x ∈ Q) ∧
    (∀ x, ∀ u ∈ Q, (x-r x)^2 ≤ (x-u)^2) ∧ outputEntropy μ Q r ≤ H

/-- Best admissible expected squared error of this one source. -/
noncomputable def distortion (μ : Measure ℝ) (k : ℕ) (H : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ Q r, admissible μ k H Q r ∧ d = ∫ x, (x-r x)^2 ∂μ}

/-- The least upper bound of those optimal distortions over variance-one sources. -/
noncomputable def worst (k : ℕ) (H : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ μ : Measure ℝ, unitSource μ ∧ d = distortion μ k H}

/-- All laws attaining the upper bound. -/
def maximizers (k : ℕ) (H : ℝ) : Set (Measure ℝ) :=
  {μ | unitSource μ ∧ distortion μ k H = worst k H}

/-- For every nontrivial cut at a non-atom, the entropy of the two sides exceeds H. -/
def noAffordableCut (μ : Measure ℝ) (H : ℝ) : Prop :=
  ∀ t : ℝ, μ {t} = 0 → 0 < μ.real (Set.Iio t) → μ.real (Set.Iio t) < 1 →
    H < Real.binEntropy (μ.real (Set.Iio t)) / Real.log 2

/-- Determine the value and the full set of maximizers for finite k. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ H : ℝ, 0 ≤ H →
    worst k H = 1 ∧ maximizers k H =
      {μ : Measure ℝ | unitSource μ ∧ (k = 1 ∨ noAffordableCut μ H)} := by
  sorry

end OMA.S_mo_410457
