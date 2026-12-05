import Mathlib

namespace OMA.S_mo_92873

structure Steps where
  cutoff : ℕ → WithTop ℝ
  ordered : Monotone cutoff
  covers : ∀ z : ℤ, ∃ j, ((z : ℝ) : WithTop ℝ) < cutoff j

noncomputable def cost (k : Steps) (z : ℤ) : ℕ := by
  classical
  exact Nat.find (k.covers z) + 1

/-- The two chains in the question share their middle variable. -/
def exampleGaps (x : Fin 7 → ℝ) : List ℝ :=
  [x 2-x 0, x 3-x 2, x 5-x 3, x 2-x 1, x 4-x 2, x 6-x 4]

theorem main :
    (∀ {n m : ℕ} (anchor : Fin n) (u v : Fin m → Fin n) (k : Steps) (B : ℕ),
      (∃ x : Fin n → ℤ, x anchor = 1 ∧ (∀ e, x (u e) < x (v e)) ∧
        ∑ e, cost k (x (v e) - x (u e)) ≤ B) ↔
      ∃ j : Fin m → ℕ, (∑ e, (j e + 1)) ≤ B ∧ ∃ y : Fin n → ℝ, y anchor = 1 ∧
        ∀ e, y (u e) + 1 ≤ y (v e) ∧
          ∀ r : ℝ, k.cutoff (j e) = r → y (v e) ≤ y (u e) + ((⌈r⌉ - 1 : ℤ) : ℝ)) ∧
    (∃ x : Fin 7 → ℝ, x 0 = 1 ∧ (∀ g ∈ exampleGaps x, 1 < g) ∧
      x 0 = x 1 ∧ ¬ (∀ i, ∃ z : ℤ, x i = z) ∧
      ∀ y : Fin 7 → ℝ, y 0 = 1 → (∀ g ∈ exampleGaps y, 1 < g) →
        ((exampleGaps x).map (fun g => if g < 10 then 1 else 2)).sum ≤
        ((exampleGaps y).map (fun g => if g < 10 then 1 else 2)).sum) := by sorry

end OMA.S_mo_92873
