import Mathlib
/-! # Generalization of the min-entropy that looks at the top n probabilities
https://mathoverflow.net/questions/432471

The finite probability vector is supplied in decreasing order. We average the surprisal over its top k entries, with their conditional weights.
-/
namespace OMA.S_mo_432471
noncomputable def mass {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p i
noncomputable def entropy {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ := mass (fun i => -(p i * Real.log (p i))) k / mass p k

theorem main : ∀ (n : ℕ) (p : Fin (n+1) → ℝ), Antitone p → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
  (∀ k, 0 < k → 0 < mass p k) ∧ entropy p 1 = -Real.log (p 0) ∧ entropy p (n+1) = -(∑ i, p i * Real.log (p i)) ∧
  (∀ k (q : Fin (n+1) → ℝ), (∀ i, i.val < k → p i = q i) → entropy p k = entropy q k) := by sorry
end OMA.S_mo_432471
