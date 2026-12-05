import Mathlib

/-!
# Symmetric spaces are quandles. Is this important?

Source: https://mathoverflow.net/questions/431846
Credit: @bry789123-star

The post states that for a group `G` with an automorphism `θ`, the homogeneous space
`G/G^θ` (with `G^θ` the fixed subgroup) carries the operation
`(g G^θ, h G^θ) ↦ g θ(g⁻¹ h) G^θ`, which is a quandle when `θ` has finite order and an
involutive quandle (`x ∗ x = x`, `x ∗ (x ∗ y) = y`, `x ∗ (y ∗ z) = (x ∗ y) ∗ (x ∗ z)`)
when `θ` is an involution. We state this for an arbitrary group (the post takes a connected
reductive Lie group; no topology is involved). "Quandle" is taken in its standard sense:
`x ∗ x = x`, each left multiplication `y ↦ x ∗ y` is bijective, and left self-distributivity.
The post's actual question (whether this structure is important) is not stated here.
-/

namespace OMA.S_mo_431846

universe u

/-- The fixed-point subgroup `G^θ` of an automorphism `θ` of `G`. -/
def fixedSubgroup {G : Type u} [Group G] (θ : MulAut G) : Subgroup G where
  carrier := {g | θ g = g}
  mul_mem' := by
    intro a b ha hb
    change θ a = a at ha
    change θ b = b at hb
    change θ (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := by
    change θ 1 = 1
    exact map_one θ
  inv_mem' := by
    intro a ha
    change θ a = a at ha
    change θ a⁻¹ = a⁻¹
    rw [map_inv, ha]

theorem main : ∀ (G : Type u) [Group G] (θ : MulAut G), (∃ n : ℕ, 0 < n ∧ θ ^ n = 1) →
    ∃ op : G ⧸ fixedSubgroup θ → G ⧸ fixedSubgroup θ → G ⧸ fixedSubgroup θ,
      (∀ g h : G, op (g : G ⧸ fixedSubgroup θ) (h : G ⧸ fixedSubgroup θ) =
          ((g * θ (g⁻¹ * h) : G) : G ⧸ fixedSubgroup θ)) ∧
      (∀ x, op x x = x) ∧
      (∀ x, Function.Bijective (op x)) ∧
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) ∧
      ((∀ g : G, θ (θ g) = g) → ∀ x y, op x (op x y) = y) := by
  sorry

end OMA.S_mo_431846
