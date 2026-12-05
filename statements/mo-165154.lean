import Mathlib

namespace OMA.S_mo_165154

open Set Filter
open scoped Topology

abbrev Coord (n : ℕ) := Fin n → ℝ

def costs {n m : ℕ} (K : ConvexCone ℝ (Coord n))
    (A : Coord n →ₗ[ℝ] Coord m) (c : Coord n →ₗ[ℝ] ℝ) (y : Coord m) : Set ℝ :=
  {v | ∃ x ∈ K, A x = y ∧ c x = v}

theorem main : ∀ (n m : ℕ) (K : ConvexCone ℝ (Coord n))
    (_selfDual : ∀ x, x ∈ K ↔ ∀ z ∈ K, 0 ≤ ∑ i, x i * z i)
    (A : Coord n →ₗ[ℝ] Coord m) (c : Coord n →ₗ[ℝ] ℝ) (b : Coord m),
    (costs K A c b).Nonempty → BddBelow (costs K A c b) →
    (b ∈ interior (A '' (K : Set (Coord n))) ↔
      ((∀ᶠ y in 𝓝 b, (costs K A c y).Nonempty ∧ BddBelow (costs K A c y)) ∧
        ContinuousAt (fun y => sInf (costs K A c y)) b)) := by
  sorry

end OMA.S_mo_165154
