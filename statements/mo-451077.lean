import Mathlib

/-!
For a finite-rank continuous L-ensemble the cardinality coefficients are integrals of Gram determinants divided by k!. For m iid proposed points and the normalizer-size-biased cloud, the cardinality coefficients pick up the distinct-index probability. The resulting explicit total variation bound is also valid on configurations because conditional locations given cardinality coincide.
Source: https://mathoverflow.net/questions/451077
-/
namespace OMA.S_mo_451077
noncomputable section
open MeasureTheory Matrix
def coeff (μ : Measure ℝ) (L : ℝ → ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ x : Fin k → ℝ, (Matrix.of fun i j : Fin k => L (x i) (x j)).det
    ∂Measure.pi (fun _ : Fin k => μ)) / (Nat.factorial k)
def keep (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => keep m k * max 0 (1-(k:ℝ)/m)

theorem main : ∀ (m K : ℕ), 0 < m → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ → ℝ → ℝ),
    let a : Fin (K+1) → ℝ := fun k => coeff μ L k
    (∀ k, 0 ≤ a k) → 0 < a 0 →
    let Z := ∑ k, a k
    let W := ∑ k, a k * keep m k
    (∑ k, |a k/Z - a k*keep m k/W|) ≤
      (∑ k, a k*((k:ℕ):ℝ)*(((k:ℕ):ℝ)-1)) / ((m:ℝ)*Z) := by
  sorry

end
end OMA.S_mo_451077
