import Mathlib

open MeasureTheory

namespace OMA.S_mo_401621

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The expectation over independent signs is the uniform average over
all Boolean sign vectors. The differences are indexed from time 1. -/
def BoundsOneSidedUMD (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (p C : ℝ) : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (ℱ : Filtration (Fin (N + 1)) m) (d : Fin N → Ω → B),
    (∀ i, MemLp (d i) (ENNReal.ofReal p) μ) →
    (∀ i, StronglyMeasurable[ℱ i.succ] (d i)) →
    (∀ i, μ[d i | ℱ i.castSucc] =ᵐ[μ] 0) →
    (∫ ω, ‖∑ i, d i ω‖ ^ p ∂μ) ^ (1 / p) ≤
      C * ((∑ s : Fin N → Bool, ∫ ω, ‖∑ i, sign (s i) • d i ω‖ ^ p ∂μ) /
        (2 : ℝ) ^ N) ^ (1 / p)

/-- MathOverflow 401621. For each p between 1 and infinity, is the one-sided
UMD constant of every finite-dimensional real Banach space bounded by a
fixed power of one plus the logarithm of the dimension plus one? -/
theorem main :
    ∀ p : ℝ, 1 < p → ∃ A : ℝ, 0 < A ∧ ∃ k : ℕ,
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
        [CompleteSpace B] [FiniteDimensional ℝ B],
        BoundsOneSidedUMD B p (A * (1 + Real.log (1 + Module.finrank ℝ B)) ^ k) := by
  sorry

end OMA.S_mo_401621
