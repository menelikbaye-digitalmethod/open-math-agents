import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Basic

/-!
# Regular contact degrees of finite sphere packings

Source: https://mathoverflow.net/questions/428945 (Fedor Nilov, Problems 1 and 2)
Credit: @OriRune

The conjunction records the positive answers for the open degrees asked about:
11 with variable radii, and each of 6, 7 and 8 with unit radii.
-/

namespace OMA.S_mo_428945

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The different balls externally tangent to ball `i`. -/
noncomputable def neighbors {n : ℕ} (c : Fin n → Space) (r : Fin n → ℝ)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => i ≠ j ∧ dist (c i) (c j) = r i + r j)

def RegularPacking {n : ℕ} (c : Fin n → Space) (r : Fin n → ℝ) (k : ℕ) : Prop :=
  (∀ i, 0 < r i) ∧
    (∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j)) ∧
    ∀ i, (neighbors c r i).card = k

theorem main :
    (∃ (n : ℕ) (c : Fin n → Space) (r : Fin n → ℝ),
      0 < n ∧ RegularPacking c r 11) ∧
    (∀ k : ℕ, 6 ≤ k → k ≤ 8 →
      ∃ (n : ℕ) (c : Fin n → Space), 0 < n ∧ RegularPacking c (fun _ => 1) k) := by
  sorry

end OMA.S_mo_428945
