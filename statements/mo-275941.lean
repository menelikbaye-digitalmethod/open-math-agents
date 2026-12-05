import Mathlib

/-!
# Local invertibility of an iterate-combination map

Source: https://mathoverflow.net/questions/275941
Credit: @marcusbuffett

The revised question asks about a neighborhood of the last iterate on which
the Gram formula has full rank. For the map with the stated ambient domain
and codomain, even local surjectivity onto an open neighborhood of its value
is impossible. The formula is written with Mathlib's total matrix inverse.
-/

namespace OMA.S_mo_275941

open scoped Matrix

def increments {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin (k + 1)) ℝ :=
  fun i j => Fin.lastCases (z i - x (Fin.last k) i)
    (fun q => x q.succ i - x q.castSucc i) j

noncomputable def combination {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) (z : Fin n → ℝ) :
    Fin n → ℝ :=
  let U := increments x z
  let w := (Uᵀ * U)⁻¹ *ᵥ (fun _ => (1 : ℝ))
  ∑ j, (w j / ∑ i, w i) • x j

theorem main : ∀ (n k : ℕ) (x : Fin (k + 1) → Fin n → ℝ) (z : Fin n → ℝ),
    LinearIndependent ℝ (Fin.snoc x z) →
    ¬ ∃ S T : Set (Fin n → ℝ), IsOpen S ∧ z ∈ S ∧ IsOpen T ∧ combination x z ∈ T ∧
      Set.SurjOn (combination x) S T := by sorry

end OMA.S_mo_275941
