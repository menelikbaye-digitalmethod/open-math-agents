import Mathlib

/-!
# Gaussian sums for random sign Toeplitz and circulant matrices

Source: https://mathoverflow.net/questions/247828/difficult-gaussian-sum-inequality-for-large-random-bernoulli-toeplitz-matrices
The linked reformulation https://mathoverflow.net/questions/248014 defines a₀
as the sum of exp(-j²) over integers.

The Bernoulli ensemble chooses the diagonal signs uniformly and independently.
In the circulant case the diagonal is taken modulo n. We interpret the
large-dimension and small-ratio requirements by uniform thresholds. The
orthogonal average uses a left-invariant Borel probability measure.
-/

namespace OMA.S_mo_247828

open MeasureTheory

abbrev Orthogonal (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

local instance (n : ℕ) : MeasurableSpace (Orthogonal n) := borel (Orthogonal n)

def IsHaarProbability {n : ℕ} (μ : Measure (Orthogonal n)) : Prop :=
  μ Set.univ = 1 ∧ ∀ R : Orthogonal n, Measure.map (fun S => R * S) μ = μ

def diagonalCount (cyclic : Bool) (m n : ℕ) : ℕ :=
  if cyclic then n else m + n - 1

def signMatrix (cyclic : Bool) (m n : ℕ)
    (signs : Fin (diagonalCount cyclic m n) → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j =>
    let d := if cyclic then (n + j.val - i.val) % n else m - 1 + j.val - i.val
    if h : d < diagonalCount cyclic m n then
      if signs ⟨d, h⟩ then 1 else -1
    else 0

noncomputable def weight {m n : ℕ} (γ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.exp (-((∑ j, x j ^ 2) + γ * ∑ i, (M.mulVec x i) ^ 2))

noncomputable def squaredNorm {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  ∑ j, (k j : ℝ) ^ 2

noncomputable def truncated {m n : ℕ} (γ τ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ := by
  classical
  exact ∑' k : Fin n → ℤ,
    if squaredNorm k ≤ τ * n then weight γ M (fun j => (k j : ℝ)) else 0

noncomputable def averaged {m n : ℕ} (μ : Measure (Orthogonal n)) (γ : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑' k : Fin n → ℤ, ∫ R : Orthogonal n,
    weight γ M (R.val.mulVec (fun j => (k j : ℝ))) ∂μ

noncomputable def thetaConstant : ℝ :=
  ∑' j : ℤ, Real.exp (-((j : ℝ) ^ 2))

noncomputable def successProbability (cyclic : Bool) (m n : ℕ)
    (μ : Measure (Orthogonal n)) (γ₀ γ₁ C₁ C₂ τ : ℝ) : ℝ := by
  classical
  let samples : Finset (Fin (diagonalCount cyclic m n) → Bool) := Finset.univ
  exact ((samples.filter (fun signs =>
    let M := signMatrix cyclic m n signs
    truncated γ₀ τ M ≤ C₁ ^ m * C₂ ^ n * averaged μ γ₁ M)).card : ℝ) / samples.card

theorem main : ∀ cyclic : Bool,
    ∃ γ₀ γ₁ C₁ C₂ τ p η : ℝ, 0 < γ₀ ∧ 0 < γ₁ ∧ 0 < C₁ ∧
      0 < C₂ ∧ C₂ < thetaConstant ∧ 1 / 2 ≤ τ ∧ 0 < p ∧ p < 1 ∧ 0 < η ∧
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → m < n → (m : ℝ) / n ≤ η →
        ∀ μ : Measure (Orthogonal n), IsHaarProbability μ →
          p ≤ successProbability cyclic m n μ γ₀ γ₁ C₁ C₂ τ := by
  sorry

end OMA.S_mo_247828
