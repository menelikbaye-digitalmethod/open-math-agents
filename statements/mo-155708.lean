import Mathlib

/-!
# Separating unit disks by circles

Source: https://mathoverflow.net/questions/155708
Credit: @strickvl

The question asks whether the separation thresholds are bounded uniformly in n.
Using a lower bound on pairwise center distances gives the equivalent monotone
formulation: dilating a configuration and its separator preserves clearance for
unit disks. Tangency is allowed on both sides.
-/

namespace OMA.S_mo_155708

abbrev Point := EuclideanSpace ℝ (Fin 2)

def CircleSeparates (n : ℕ) (x : Fin (2 * n) → Point) : Prop :=
  ∃ (o : Point) (r : ℝ) (inside : Finset (Fin (2 * n))), 0 < r ∧
    inside.card = n ∧
    (∀ i ∈ inside, dist (x i) o + 1 ≤ r) ∧
    (∀ i ∉ inside, r + 1 ≤ dist (x i) o)

theorem main : ∃ D : ℝ, 2 < D ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ x : Fin (2 * n) → Point,
      (∀ i j, i ≠ j → D ≤ dist (x i) (x j)) → CircleSeparates n x := by
  sorry

end OMA.S_mo_155708
