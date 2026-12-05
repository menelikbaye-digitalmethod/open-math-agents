import Mathlib

namespace OMA.S_mo_364052

open MeasureTheory
abbrev Idx (n : ℕ) := Fin (n + 1)
abbrev Ortho (n : ℕ) := Matrix.orthogonalGroup (Idx n) ℝ

instance {n : ℕ} : MeasurableSpace (Ortho n) := borel _

instance {n : ℕ} : BorelSpace (Ortho n) := ⟨rfl⟩

def positive (n : ℕ) : Set (Ortho n) := {U | U.val.det = 1}

noncomputable def monomial {n k : ℕ} (i j : Fin k → Idx n) (U : Ortho n) : ℝ :=
  ∏ l, U.val (i l) (j l)

theorem main : ∀ (n : ℕ) (μ : Measure (Ortho n)) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (k : ℕ) (i j : Fin (2*k) → Idx n),
    (∫ U in positive n, monomial i j U ∂μ) / μ.real (positive n) =
      (∫ U, monomial i j U ∂μ) +
      ∑ σ : Equiv.Perm (Idx n), (Equiv.Perm.sign σ : ℤ) *
        ∫ U : Ortho n, monomial i j U * (∏ a, U.val (σ a) a) ∂μ := by
  sorry

end OMA.S_mo_364052
