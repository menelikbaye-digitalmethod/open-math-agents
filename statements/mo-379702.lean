import Mathlib
/-! # Is the class group of a cyclotomic field cyclic?
Source: https://mathoverflow.net/questions/379702

A precise ideal-theoretic criterion for cyclicity, valid for every conductor. -/
namespace OMA.S_mo_379702
open NumberField
noncomputable def bound (K : Type) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
      Real.sqrt |(discr K : ℝ)|)
theorem main : ∀ (n : ℕ) [NeZero n], let K := CyclotomicField n ℚ; let R := 𝓞 K; let h := classNumber K;
  IsCyclic (ClassGroup R) ↔
    ∀ p : ℕ, p.Prime → p ∣ h →
      ∃ I : nonZeroDivisors (Ideal R),
        (Ideal.absNorm (I : Ideal R) : ℝ) ≤ bound K ∧
          ¬ Submodule.IsPrincipal ((I : Ideal R) ^ (h / p)) := by sorry
end OMA.S_mo_379702
