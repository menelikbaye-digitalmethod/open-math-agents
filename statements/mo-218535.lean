import Mathlib

open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_218535

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def gramMatrix (φ : Fin n → H) : Mat n :=
  fun i j ↦ @inner ℝ H _ (φ i) (φ j)

noncomputable def synthesis (φ : Fin n → H) (c : Vec n) : H :=
  ∑ i, c i • φ i

noncomputable def regularized (φ : Fin n → H) (v : ℝ) : Mat n :=
  gramMatrix φ + v • 1

noncomputable def coeff (U : Mat n) (d : Vec n) (v : ℝ) (y : Euc n) : Vec n :=
  U *ᵥ fun i ↦ (Uᵀ *ᵥ (fun j ↦ y j)) i / (d i+v)

noncomputable def normSq (φ : Fin n → H) (U : Mat n) (d : Vec n) (v : ℝ) (y : Euc n) : ℝ :=
  ‖synthesis φ (coeff U d v y)‖^2

noncomputable def standard (n : ℕ) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

noncomputable def observations (φ : Fin n → H) (v : ℝ) : Measure (Euc n) :=
  multivariateGaussian 0 (regularized φ v)

noncomputable def weightedSquares (w z : Vec n) : ℝ :=
  ∑ i, w i * (z i)^2

noncomputable def weights (d : Vec n) (v : ℝ) : Vec n :=
  fun i ↦ d i/(d i+v)

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ)
    (φ : Fin n → H) (v : ℝ), 0 ≤ v →
    (∀ c : Vec n, ‖synthesis φ c‖^2 = c ⬝ᵥ (gramMatrix φ *ᵥ c)) ∧
    ∃ (U : Mat n) (d : Vec n),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ gramMatrix φ = U * diagonal d * Uᵀ ∧
      (∀ i, 0 ≤ d i ∧ weights d v i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ y : Euc n, 0 < v → regularized φ v *ᵥ coeff U d v y = fun i ↦ y i) ∧
      (observations φ v).map (normSq φ U d v) = (standard n).map (weightedSquares (weights d v)) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ i, t * weights d v i < 1/2) →
        Integrable (fun y ↦ Real.exp (t * normSq φ U d v y)) (observations φ v) ∧
        mgf (normSq φ U d v) (observations φ v) t =
          ∏ i, (Real.sqrt (1-2*t*weights d v i))⁻¹ ∧
        ∀ q : ℝ, (observations φ v).real {y | q ≤ normSq φ U d v y} ≤
          Real.exp (-t*q) * ∏ i, (Real.sqrt (1-2*t*weights d v i))⁻¹) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        (observations φ v).real
          {y | 2*n*Real.log 2 + 4*Real.log (1/δ) ≤ normSq φ U d v y} ≤ δ) := by
  sorry

end OMA.S_mo_218535

