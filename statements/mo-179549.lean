import Mathlib

namespace OMA.S_mo_179549

/-- Twice the combinatorial Laplacian quadratic form, summing both orientations. -/
noncomputable def energy {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if G.Adj i j then (x i - x j)^2 else 0

/-- Rayleigh's characterization of the second smallest Laplacian eigenvalue
on the orthogonal complement of the constant vectors. -/
def IsGap {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) : Prop :=
  (∀ x : Fin n → ℝ, ∑ i, x i = 0 → 2*r*(∑ i, (x i)^2) ≤ energy G x) ∧
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 ∧ 2*r*(∑ i, (x i)^2) = energy G x

/-- MO 179549. Submodularity fails even with connected edge intersection,
so all four graphs in the submodularity inequality are connected. -/
theorem main :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (G H : SimpleGraph (Fin n)), (G ⊓ H).Connected →
      ∀ a b c d : ℝ, IsGap G a → IsGap H b → IsGap (G ⊓ H) c → IsGap (G ⊔ H) d →
        c + d ≤ a + b := by sorry

end OMA.S_mo_179549
