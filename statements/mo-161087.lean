import Mathlib

namespace OMA.S_mo_161087

open Set

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def point {m n : ℕ} (v : Fin n → Space m) (a : Fin n → ℝ) : Space m :=
  ∑ i, a i • v i

def count {N n : ℕ} (c : Fin n → Fin (N + 1)) : ℕ := ∑ i, (c i : ℕ)

noncomputable def weights {N n : ℕ} (c : Fin n → Fin (N + 1)) (i : Fin n) : ℝ :=
  ((c i : ℕ) : ℝ) / count c

theorem main : ∀ (m n : ℕ) (S : Set (Space m)) (φ : Space m → ℝ)
    (v : Fin n → Space m) (y : Space m) (g : Space m →L[ℝ] ℝ),
    StrictConvexOn ℝ S φ → (∀ i, v i ∈ S) → y ∈ S → HasFDerivWithinAt φ g S y →
    let D := fun x => φ x - φ y - g (x - y)
    ∀ a ∈ stdSimplex ℝ (Fin n),
      ((∀ b ∈ stdSimplex ℝ (Fin n), D (point v a) ≤ D (point v b)) ↔
        ∀ (N : ℕ) (c : Fin n → Fin (N + 1)), 0 < count c →
          D (point v a) ≤ D (point v (weights c))) ∧
      (∀ N : ℕ, 0 < N → ∃ c : Fin n → Fin (N + 1), 0 < count c ∧
        D (point v (weights c)) ≤ D (point v a) +
          (∑ i, |D (v i) - D (point v a)|) / N) := by
  sorry

end OMA.S_mo_161087
