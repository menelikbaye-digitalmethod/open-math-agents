import Mathlib

/-! # When (if ever) are the weights from Smolyak (sparse grid) cubature positive?
Source: https://mathoverflow.net/questions/265041 -/
namespace OMA.S_mo_265041

noncomputable def delta (Q : ℕ → ℝ →₀ ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  match i with
  | 0 => Q 0 x
  | j+1 => Q (j+1) x - Q j x

noncomputable def grid (Q : ℕ → ℝ →₀ ℝ) : (n : ℕ) → ℕ → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | n+1, l, x => ∑ i ∈ Finset.range (l+1), delta Q i (x 0) * grid Q n (l-i) (fun j => x j.succ)

def Exact (μ : MeasureTheory.Measure ℝ) (Q : ℝ →₀ ℝ) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d → Q.sum (fun x w => w * p.eval x) = ∫ x, p.eval x ∂μ

theorem main :
    ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (Q : ℕ → ℝ →₀ ℝ),
      (∀ s : Finset ℝ, μ (↑s : Set ℝ) = 0) →
      (∀ p : Polynomial ℝ, MeasureTheory.Integrable (fun x => p.eval x) μ) →
      (∀ i, Exact μ (Q i) 0) → (∀ d, ∃ i, Exact μ (Q i) d) →
      ∃ (n l : ℕ) (x : Fin n → ℝ), grid Q n l x < 0 := by sorry
end OMA.S_mo_265041
