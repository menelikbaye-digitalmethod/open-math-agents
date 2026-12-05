import Mathlib

/-!
For MO 201827, consider two unit ℓ¹ balls in ℝⁿ whose centers differ by t ≥ 0 in one coordinate. Their intersection is exactly the ℓ¹ ball centered halfway between them and of radius 1 − t/2 (empty if t > 2). Thus for 0 ≤ t < 2 this intersection is a cross-polytope with only 2n vertices. Here x is the distinguished coordinate and s is the sum of absolute values of the remaining coordinates.
Source: https://mathoverflow.net/questions/201827
-/
namespace OMA.S_mo_201827

theorem main : ∀ (t x s : ℝ) (ht : 0 ≤ t),
    (|x| + s ≤ 1 ∧ |x - t| + s ≤ 1) ↔
      |x - t / 2| + s ≤ 1 - t / 2 := by
  sorry
end OMA.S_mo_201827
