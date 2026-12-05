import Mathlib

/-!
# Eigenvalues and matrix sparsity

Source: https://mathoverflow.net/questions/107121
Credit: @marcusbuffett

The author specifies in the comments that sparsity means the percentage
of zero entries. For fixed dimension this is determined by their count.
We take the spectral radius after extending real entries to the complex field.
-/

namespace OMA.S_mo_107121

noncomputable def zeros {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = 0).card

theorem main : ∀ (n : ℕ), 0 < n → ∀ (x y : ℝ), x ≤ y →
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, A i j ∈ Set.Icc x y) → (∀ i j, B i j ∈ Set.Icc x y) →
      zeros A = zeros B →
      spectralRadius ℂ (A.map Complex.ofReal) = spectralRadius ℂ (B.map Complex.ofReal) := by sorry

end OMA.S_mo_107121
