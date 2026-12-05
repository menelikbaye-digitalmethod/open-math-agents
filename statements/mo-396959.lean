import Mathlib

/-!
# Inverting a size-biased Laplace transform using its first moment

Source: https://mathoverflow.net/questions/396959. The Laplace rate here
is s, corresponding to 2s in the question. The spectrum contains m+1
positive values counted with multiplicity, and their probabilities are
proportional to the values themselves.
-/
namespace OMA.S_mo_396959
open Filter Topology

noncomputable def transform {n : ℕ} (h : Fin n → ℝ) (s : ℝ) :=
  (∑ i, h i * Real.exp (-s*h i))/(∑ i, h i)

def hasMean {n : ℕ} (h : Fin n → ℝ) (μ : ℝ) :=
  (∑ i, h i ^ 2) = μ*(∑ i, h i)

noncomputable def worst (m : ℕ) (s : ℝ) :=
  sSup {v : ℝ | ∃ h : Fin (m+1) → ℝ,
    (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v=transform h s}

theorem main :
    (∀ (m : ℕ) (h : Fin (m+1) → ℝ) (μ s : ℝ),
      (∀ i, 0 < h i) → hasMean h μ → 0 < μ → 0 < s →
      Real.exp (-s*μ) ≤ transform h s ∧
      transform h s ≤ Real.exp (-s*μ)+(m:ℝ)*Real.exp (-1)/(s*μ)) ∧
    (∀ m : ℕ, Tendsto (fun s => s*worst m s) atTop (𝓝 ((m:ℝ)*Real.exp (-1)))) := by
  sorry

end OMA.S_mo_396959
