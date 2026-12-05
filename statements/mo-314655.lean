import Mathlib

namespace OMA.S_mo_314655

theorem main :
    ∀ (α s : ℝ) (Φ Ψ U : ℝ → ℝ),
      (∀ x : ℝ, s - Φ x ≠ 0) →
      (∀ x : ℝ, U x = 1 / (s - Φ x) + (Ψ x / (s - Φ x)) * U (x - α)) →
      ∀ (n : ℕ) (x : ℝ),
        U x =
          (Finset.sum (Finset.range n) (fun k : ℕ =>
            (Finset.prod (Finset.range k) (fun j : ℕ =>
              Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α)))) *
            (1 / (s - Φ (x - (k : ℝ) * α))))) +
          (Finset.prod (Finset.range n) (fun j : ℕ =>
            Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α)))) *
          U (x - (n : ℝ) * α) := by sorry

end OMA.S_mo_314655
