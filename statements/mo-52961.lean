import Mathlib

/-!
# A computable thin additive basis and its counting function

Source: https://mathoverflow.net/questions/52961
Credit: @strickvl

Representations are unordered and allow repeated summands. The logarithmic
bounds are asymptotic, while the basis represents every nonnegative integer.
Computability means there is a terminating algorithm to decide membership.
-/

namespace OMA.S_mo_52961

open Filter

noncomputable def representations (B : Set ℕ) (h n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin h → Fin (n+1) =>
    Monotone f ∧ (∀ i, (f i).val ∈ B) ∧ (∑ i, (f i).val) = n)).card

noncomputable def count (B : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact Nat.cast ((Finset.Icc 1 n).filter (fun i => i ∈ B)).card

noncomputable def growth (h n : ℕ) : ℝ := ((n : ℝ) * Real.log n) ^ (1 / (h : ℝ))

def logarithmic (B : Set ℕ) (h : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.log n ≤ representations B h n ∧
      (representations B h n : ℝ) ≤ C * Real.log n

theorem main : ∀ h : ℕ, 2 ≤ h →
    (∃ B : Set ℕ, ComputablePred (fun n => n ∈ B) ∧
      (∀ n, 0 < representations B h n) ∧ logarithmic B h ∧
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => count B n / growth h n) atTop (nhds L)) ∧
    (∀ B : Set ℕ, logarithmic B h → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, c * growth h n ≤ count B n ∧ count B n ≤ C * growth h n) := by
  sorry

end OMA.S_mo_52961
