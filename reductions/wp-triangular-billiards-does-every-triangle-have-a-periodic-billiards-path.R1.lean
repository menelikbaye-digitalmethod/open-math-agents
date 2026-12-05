import OMAStatements.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

-- Reduction wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1 of step wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path
-- Credit: @Oceanswave

/-!
# Similarity Normalization and Fagnano Orthic 3-Cycle Discharge for Triangular Billiards

Normalizes every non-degenerate triangle in `Plane = EuclideanSpace ℝ (Fin 2)` by cyclic vertex
permutation, translation, scaling, rotation, and reflection to a canonical triangle with longest
base `v 0 = (0, 0)`, `v 1 = (1, 0)`, and apex `v 2 = (x, y)` satisfying `0 < x ≤ 1 / 2` and
`0 < y`. Explicitly discharges all acute triangles (`x < x ^ 2 + y ^ 2`) via Fagnano's period-3
orthic billiard orbit, reducing the conjecture to the compact non-acute half-disk
`0 < x ≤ 1 / 2 ∧ 0 < y ∧ x ^ 2 + y ^ 2 ≤ x`.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

def H1 : Prop :=
  (∀ x y : ℝ, 0 < x → x ≤ 1 / 2 → 0 < y → x ^ 2 + y ^ 2 ≤ x →
    HasPeriodicBilliardPath
      ![WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ),
        WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
        WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)]) →
  (∀ v : Fin 3 → Plane, AffineIndependent ℝ v → HasPeriodicBilliardPath v)

def H2 : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ 1 / 2 → 0 < y → x ^ 2 + y ^ 2 ≤ x →
    HasPeriodicBilliardPath
      ![WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ),
        WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
        WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)]

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1
