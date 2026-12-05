import Mathlib

namespace OMA.S_arxiv_2310_06185

open scoped InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def polytope {n m : ℕ} (a : Fin m → Space n) (b : Fin m → ℝ) : Set (Space n) :=
  {x | ∀ i, ⟪a i, x⟫_ℝ + b i ≤ 0}

noncomputable def radial {n : ℕ} (ρ : ℝ) (x : Space n) : Space n :=
  (ρ / ‖x‖) • x

-- All positions are in coordinates based at the circumscribing ball's center.
noncomputable def center {n : ℕ} (ρ : ℝ) (v a : Space n) : ℕ → Space n
  | 0 => radial ρ a
  | k + 1 => radial ρ (center ρ v a k - v)

theorem main :
    ∀ {n m : ℕ} (a : Fin m → Space n) (b : Fin m → ℝ) (v : Space n) (R ρ : ℝ),
    0 < n → n < m → v ≠ 0 → 0 < R → 0 < ρ →
    (polytope a b).Nonempty →
    (∀ i, ∃ x : Space n, ⟪a i, x⟫_ℝ + b i = 0 ∧
      ∀ j, j ≠ i → ⟪a j, x⟫_ℝ + b j < 0) →
    (∀ x ∈ polytope a b, ‖x‖ ≤ R) →
    (∀ x ∈ polytope a b, (∀ y ∈ polytope a b, ‖y - v‖ ≤ ‖x - v‖) → ‖x‖ = R) →
    (∀ i, a i ∉ Submodule.span ℝ {v}) →
    v ∈ convexHull ℝ (Set.range fun i => center ρ v (a i) 0) →
    ∃ k : ℕ, v ∉ convexHull ℝ (Set.range fun i => center ρ v (a i) k) := by
  sorry

end OMA.S_arxiv_2310_06185
