import Mathlib

/-!
Bogoya, Serra-Capizzano and Vassalos, Conjecture 1.2. For real even
symbols the Fourier coefficients are cosine integrals on the half interval.
The characteristic polynomial identity below lists the generalized eigenvalues
of the Toeplitz pencil with multiplicity. Positivity of the weight makes its
Toeplitz matrix invertible. The expansion uses the grid jπ/(n+1), 1 ≤ j ≤ n.

Source: https://arxiv.org/abs/2203.11338
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2203_11338
open Real Set MeasureTheory

noncomputable def toeplitz (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => (∫ x in 0..π, w x * cos (((j.val : ℝ) - k.val) * x)) / π

def symbol (w : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-π) π, w (-x) = w x) ∧ IntervalIntegrable w volume 0 π

theorem main : ∀ f : ℝ → ℝ, ∃ ρ : ℕ → ℝ → ℝ,
    (∀ k, 0 < k → ContinuousOn (ρ k) (Ioo 0 π)) ∧
    ∀ l g : ℝ → ℝ, symbol l → symbol g → (∀ x ∈ Ioo 0 π, 0 < g x) →
    (∀ x ∈ Ioo 0 π, f x = l x / g x) → StrictMonoOn f (Ioo 0 π) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ s : Fin n → ℝ, Monotone s ∧ (∀ i, s i ∈ Ioo 0 π) ∧
        (∀ r : ℝ, (toeplitz l n - r • toeplitz g n).det =
          (toeplitz g n).det * ∏ i, (f (s i) - r)) ∧
        ∀ i, let h : ℝ := 1 / (n + 1 : ℝ)
             let θ := π * (i.val + 1 : ℝ) * h
             |s i - θ - ∑ k ∈ Finset.range K, ρ (k+1) θ * h^(k+1)| ≤ C * h^(K+1) := by sorry

end OMA.S_arxiv_2203_11338
