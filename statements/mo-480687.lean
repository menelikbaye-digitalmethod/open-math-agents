import Mathlib

/-!
# Meromorphic continuation of an integral over a simplex

Source: https://mathoverflow.net/questions/480687 (pisco)
Credit: @SaveEnergy
-/

namespace OMA.S_mo_480687

/-- The restriction to real coordinates of a finite product of complex linear
polynomials, including their constant terms. -/
noncomputable def factorProduct {n m : ℕ} (a : Fin m → Fin n → ℂ)
    (b : Fin m → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∏ j, (b j + ∑ i, a j i * (x i : ℂ))

/-- The complex power in the integral uses the principal logarithm. A pole
of multiplicity r has signed meromorphic order -r. -/
theorem main :
    ∀ (n m : ℕ) (V : Affine.Simplex ℝ (Fin n → ℝ) n)
      (a : Fin m → Fin n → ℂ) (b : Fin m → ℂ),
    (∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0) →
    ∀ E : (Fin n → ℂ) → ℂ, Differentiable ℂ E →
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, 0 ≤ s.re →
        F s = ∫ x in V.closedInterior,
          (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) ∧
      ∀ k : ℕ, 0 < k →
        ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F (-(k : ℂ)) := by
  sorry

end OMA.S_mo_480687
