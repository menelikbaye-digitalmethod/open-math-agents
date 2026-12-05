import Mathlib
/-! # A two-point risk bound for low-rank trace regression
Source: https://mathoverflow.net/questions/207382
-/
namespace OMA.S_mo_207382
open MeasureTheory
open scoped ENNReal
abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ
def frobSq {p q} (B : Mat p q) : ℝ := ∑ i, ∑ j, (B i j)^2
def signal {n p q} (X : Fin n → Mat p q) (B : Mat p q) (k : Fin n) := ∑ i, ∑ j, X k i j * B i j
/-- Observation law: the fixed noise law translated by the vector of trace measurements. -/
noncomputable def law {n p q} (X : Fin n → Mat p q) (μ : Measure (Fin n → ℝ)) (B : Mat p q) := μ.map (fun z => signal X B + z)
noncomputable def risk {n p q} (X : Fin n → Mat p q) (μ : Measure (Fin n → ℝ)) (T : (Fin n → ℝ) → Mat p q) (B : Mat p q) := ∫⁻ y, ENNReal.ofReal (frobSq (T y - B)) ∂(law X μ B)
/-- Any positive common mass of the two observation laws yields a worst-case expected squared Frobenius error lower bound on rank-one alternatives, without RIP. -/
theorem main : ∀ {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (X : Fin n → Mat p q) (H : Mat p q), H.rank = 1 → ∀ (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (ν : Measure (Fin n → ℝ)), 0 < ν Set.univ → ν ≤ law X μ H → ν ≤ law X μ (-H) → ∀ (T : (Fin n → ℝ) → Mat p q), (∀ i j, Measurable fun y => T y i j) → ENNReal.ofReal (frobSq H) * ν Set.univ ≤ max (risk X μ T H) (risk X μ T (-H)) := by sorry
end OMA.S_mo_207382
