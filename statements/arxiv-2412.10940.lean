import Mathlib

open scoped BigOperators ComplexOrder
open MeasureTheory

namespace OMA.S_arxiv_2412_10940

abbrev TensorIndex (n m : ℕ) := Fin m → Fin (n + 2)

abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ

noncomputable local instance (n : ℕ) : MeasurableSpace (SU n) := borel (SU n)

noncomputable def tensorPower {n m : ℕ} (z : Fin (n + 2) → ℂ) :
    TensorIndex n m → ℂ :=
  fun a => ∏ l : Fin m, z (a l)

noncomputable def coherentMatrix {n m : ℕ} (z : Fin (n + 2) → ℂ) :
    Matrix (TensorIndex n m) (TensorIndex n m) ℂ :=
  fun a b => tensorPower z a * star (tensorPower z b)

def SupportedOnSymmetricTensors {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) : Prop :=
  ∀ (a b : TensorIndex n m) (σ : Equiv.Perm (Fin m)),
    ρ (a ∘ σ) b = ρ a b ∧ ρ a (b ∘ σ) = ρ a b

noncomputable def husimi {n m : ℕ}
    (ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ) (U : SU n) : ℝ :=
  let v : TensorIndex n m → ℂ := tensorPower (fun a => U.val a 0)
  (dotProduct (fun a => star (v a)) (ρ.mulVec v)).re

/-- Theorem 1.2, the equality cases of the symmetric Wehrl inequality. -/
theorem main :
    ∀ (n m : ℕ), 1 ≤ m →
      ∀ (μ : Measure (SU n)) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ],
      ∀ Φ : ℝ → ℝ, StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) Φ →
      ∀ ρ : Matrix (TensorIndex n m) (TensorIndex n m) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → SupportedOnSymmetricTensors ρ →
        (((∫ U : SU n, Φ (husimi ρ U) ∂μ) =
          ∫ s in (0 : ℝ)..1, Φ ((1 - s ^ (1 / ((n : ℝ) + 1))) ^ m)) ↔
          ∃ z : Fin (n + 2) → ℂ, (∑ a : Fin (n + 2), ‖z a‖ ^ 2) = 1 ∧
            ρ = coherentMatrix z) := by
  sorry

end OMA.S_arxiv_2412_10940
