import Mathlib

open MeasureTheory
open scoped BigOperators ContDiff

namespace OMA.S_arxiv_1905_08203

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def criticalPower (n : ℕ) : ℝ := ((n : ℝ) + 2) / ((n : ℝ) - 2)

def IsTest {n : ℕ} (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

noncomputable def partialDeriv {n : ℕ} (φ : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ φ x (fun j => if j = i then 1 else 0)

/-- The homogeneous Sobolev space represented by its weak gradient. -/
def HasWeakGradient {n : ℕ} (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  MemLp u (ENNReal.ofReal (criticalPower n + 1)) volume ∧
    (∀ i, MemLp (fun x => g x i) 2 volume) ∧
    ∀ φ : Space n → ℝ, IsTest φ → ∀ i : Fin n,
      (∫ x, u x * partialDeriv φ x i) = -(∫ x, g x i * φ x)

noncomputable def gradientNorm {n : ℕ} (g : Space n → Space n) : ℝ :=
  Real.sqrt (∫ x, ∑ i, (g x i) ^ 2)

/-- The dual norm of the distributional critical Sobolev residual. -/
noncomputable def residualNorm {n : ℕ} (u : Space n → ℝ) (g : Space n → Space n) : ℝ :=
  sSup {r : ℝ | ∃ φ : Space n → ℝ, IsTest φ ∧
    gradientNorm (partialDeriv φ) ≤ 1 ∧ r = |∫ x,
      -(∑ i, g x i * partialDeriv φ x i) +
        u x * Real.rpow (|u x|) (criticalPower n - 1) * φ x|}

def squaredDistance {n : ℕ} (x z : Space n) : ℝ :=
  ∑ i, (x i - z i) ^ 2

noncomputable def bubble {n : ℕ} (z : Space n) (s : ℝ) (x : Space n) : ℝ :=
  Real.rpow ((n : ℝ) * ((n : ℝ) - 2)) (((n : ℝ) - 2) / 4) *
    Real.rpow (s / (1 + s ^ 2 * squaredDistance x z)) (((n : ℝ) - 2) / 2)

noncomputable def bubbleGradient {n : ℕ} (z : Space n) (s : ℝ)
    (x : Space n) (j : Fin n) : ℝ :=
  -((n : ℝ) - 2) * s ^ 2 * (x j - z j) * bubble z s x / (1 + s ^ 2 * squaredDistance x z)

/-- The scale and distance alternatives in Definition 3.1 with positive denominators cleared. -/
def Interacting {n m : ℕ} (δ : ℝ) (z : Fin m → Space n) (s : Fin m → ℝ) : Prop :=
  ∀ i j, i ≠ j →
    s i ≤ δ * s j ∨ s j ≤ δ * s i ∨ 1 ≤ δ * s i * s j * squaredDistance (z i) (z j)

noncomputable def gradientError {n m : ℕ} (g : Space n → Space n)
    (z : Fin m → Space n) (s : Fin m → ℝ) : ℝ :=
  gradientNorm (fun x j => g x j - ∑ i, bubbleGradient (z i) (s i) x j)

/-- Theorem 3.3 of https://arxiv.org/html/1905.08203. -/
theorem main :
    ∀ n m : ℕ, 3 ≤ n → n ≤ 5 → 0 < m →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
          ∀ (z : Fin m → Space n) (s : Fin m → ℝ),
            (∀ i, 0 < s i) → Interacting δ z s → gradientError g z s ≤ δ →
            ∃ (newCenter : Fin m → Space n) (newScale : Fin m → ℝ),
              let bound := C * residualNorm u g
              (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
              ∀ i j, i ≠ j →
                (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower n) *
                  bubble (newCenter j) (newScale j) x) ≤ bound := by
  sorry

end OMA.S_arxiv_1905_08203
