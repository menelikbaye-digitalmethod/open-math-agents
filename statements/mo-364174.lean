import Mathlib

/-!
# Maximizing distance on the strictly positive part of a unit sphere

Source: https://mathoverflow.net/questions/364174
Credit: @marcusbuffett

Both the number of points and the dimension range over all integers at least
three. We square the Euclidean distances, which preserves their ordering.
Every configuration of distinct points has another with larger minimum
distance, so the requested maximum does not exist on the specified open orthant.
-/
namespace OMA.S_mo_364174

def positiveUnit {n k : ℕ} (p : Fin k → Fin n → ℝ) : Prop :=
  (∀ i j, 0 < p i j) ∧ ∀ i, ∑ j, (p i j)^2 = 1

noncomputable def sqDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ j, (x j - y j)^2

noncomputable def separation {n k : ℕ} (p : Fin (k+3) → Fin n → ℝ) : ℝ :=
  Finset.univ.offDiag.inf' (show (Finset.univ : Finset (Fin (k+3))).offDiag.Nonempty from
    ⟨(0,1), by simp [Finset.mem_offDiag]⟩) (fun z => sqDist (p z.1) (p z.2))

theorem main : ∀ (n k : ℕ) (p : Fin (k+3) → Fin (n+3) → ℝ),
    positiveUnit p → 0 < separation p →
    ∃ q : Fin (k+3) → Fin (n+3) → ℝ, positiveUnit q ∧ separation p < separation q := by sorry

end OMA.S_mo_364174
