import Mathlib

/-! GPS calculations under L^p norms. https://mathoverflow.net/questions/221778 -/
namespace OMA.S_mo_221778

/-- The ℓ^p distance in dimension d. -/
noncomputable def distP (d : ℕ) (p : ℝ) (x y : Fin d → ℝ) : ℝ :=
  (∑ j, |x j - y j| ^ p) ^ (1 / p)

/-- Externally tangent spheres are represented by their center and positive radius. -/
def solutions (d : ℕ) (p : ℝ) (c : Fin (d+1) → Fin d → ℝ) (r : Fin (d+1) → ℝ) : Set ((Fin d → ℝ) × ℝ) :=
  {s | 0 < s.2 ∧ ∀ i, distP d p s.1 (c i) = s.2 + r i}

/-- Even for four strictly separated ℓ³ balls in dimension three, the set of externally tangent spheres can be infinite. -/
theorem main : ∃ (c : Fin 4 → Fin 3 → ℝ) (r : Fin 4 → ℝ),
    (∀ i, 0 < r i) ∧ (∀ i j, i ≠ j → r i + r j < distP 3 3 (c i) (c j)) ∧
      (solutions 3 3 c r).Infinite := by sorry

end OMA.S_mo_221778
