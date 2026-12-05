import Mathlib

/-! Source: https://mathoverflow.net/questions/411905 -/

namespace OMA.S_mo_411905

def rowRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |A i j|

def weightedDominance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| * w j < A i i * w i

/-- Positive diagonal scaling yields a Gershgorin criterion for the open
right half-plane even when an original disc extends into the left half-plane. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∃ w, weightedDominance A w) →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ →
        0 < μ.re) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧
      (∀ i, 0 < A i i) ∧ (∃ i, A i i < rowRadius A i) ∧
      ∃ w, weightedDominance A w) := by sorry

end OMA.S_mo_411905
