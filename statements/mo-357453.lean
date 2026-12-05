import Mathlib

/-!
# Groups in which non-central commuting elements have the same centralizer
Property (P) of a group G: for any two non-central elements x, y with y in the
centralizer of x, the centralizers of x and y coincide. This file formalizes the
three concrete claims the question makes: the dihedral group of order 8 and the
quaternion group of order 8 are non-abelian and have (P), and for every n >= 5
the symmetric group S_n does not have (P) (the question gives the witnesses
x = (1 2), y = (3 4), (2 5)). It does NOT formalize the actual questions
(literature on (P), classification for small order).

In the formalization "x is non-central" is spelled out as the existence of a
group element not commuting with x, and "C(y) = C(x)" as equivalence of
commutation with y and with x for all group elements. D_8 is
`DihedralGroup 4` (order 8) and Q_8 is `QuaternionGroup 2` (order 8).

Source: https://mathoverflow.net/questions/357453

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_357453

/-- Property (P): non-central commuting elements have the same centralizer. -/
def PropP (G : Type) [Group G] : Prop :=
  ∀ x y : G, (∃ z : G, z * x ≠ x * z) → (∃ z : G, z * y ≠ y * z) → y * x = x * y →
    ∀ z : G, (z * y = y * z ↔ z * x = x * z)

/-- The group is non-abelian. -/
def NonAbelian (G : Type) [Group G] : Prop := ∃ a b : G, a * b ≠ b * a

theorem main :
    (NonAbelian (DihedralGroup 4) ∧ PropP (DihedralGroup 4)) ∧
    (NonAbelian (QuaternionGroup 2) ∧ PropP (QuaternionGroup 2)) ∧
    (∀ n : ℕ, 5 ≤ n → ¬ PropP (Equiv.Perm (Fin n))) := by sorry

end OMA.S_mo_357453
