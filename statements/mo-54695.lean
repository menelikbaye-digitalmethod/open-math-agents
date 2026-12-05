import Mathlib

namespace OMA.S_mo_54695

open Matrix

noncomputable def centered {n p d : ℕ} (X : Fin n → Fin p → Fin d → ℝ) :
    Matrix (Fin n × Fin d) (Fin p) ℝ :=
  fun t j => (X t.1 j t.2 - (∑ i, X i j t.2) / n) / Real.sqrt n

theorem main : ∀ (n p d : ℕ), 0 < n → 0 < p → 0 < d →
    ∀ X : Fin n → Fin p → Fin d → ℝ,
    let A := centered X
    ∃ (b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (v : Fin p → ℝ),
      Antitone v ∧ (∀ j, 0 ≤ v j) ∧
      (∀ j, (A.transpose * A) *ᵥ ⇑(b j) = v j • ⇑(b j)) ∧
      ∀ i j, (A *ᵥ ⇑(b i)) ⬝ᵥ (A *ᵥ ⇑(b j)) = if i = j then v j else 0 := by
  sorry

end OMA.S_mo_54695
