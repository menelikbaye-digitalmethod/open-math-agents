import Mathlib

/-! Source: https://mathoverflow.net/questions/395499 -/

open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace OMA.S_mo_395499

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The least length of a list of transpositions taking one permutation to the other. -/
noncomputable def cayley {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  sInf { k | ∃ l : List (Equiv.Perm (Fin n)),
    l.length = k ∧ (∀ p ∈ l, Equiv.Perm.IsSwap p) ∧ σ * l.prod = τ }

/-- Intrinsic distance for the induced Frobenius Riemannian metric on the
orthogonal group. The infimum over an empty family of paths is infinity. -/
noncomputable def intrinsic {n : ℕ} (A B : Mat n) : ℝ≥0∞ :=
  ⨅ γ : { f : ℝ → Mat n // ContinuousOn f (Set.Icc 0 1) ∧ f 0 = A ∧ f 1 = B ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 },
    eVariationOn γ.val (Set.Icc 0 1)

/-- The proposed dimension-independent two-sided comparison. -/
theorem main : ∃ c : ℝ≥0, ∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
    intrinsic (σ.permMatrix ℝ) (τ.permMatrix ℝ) ≤ (cayley σ τ : ℝ≥0∞) ∧
      (cayley σ τ : ℝ≥0∞) ≤ (c : ℝ≥0∞) * intrinsic (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by sorry

end OMA.S_mo_395499
