import Mathlib

/-!
# Equitable 4-colorings of planar triangulations

Source: https://mathoverflow.net/questions/381907
Credit: @zarnab222-dev

In an equitable coloring the sizes of the color classes differ by at most 1. Asking about equitable
4-colorings of (near) triangulations, the source asserts: It is relatively easy to identify classes of
triangulations that cannot be equitably colored, e.g., wheel graphs, and pictures a wheel with 11 rim
vertices. Small wheels can be equitably 4-colored (the wheel with 3 rim vertices is K4), so this states
the assertion for every wheel with n >= 7 rim vertices, a range containing the pictured wheel.
Conventions: the wheel on n+1 vertices has hub 0 adjacent to all others and rim vertices 1, ..., n
forming the cycle 1 - 2 - ... - n - 1; a 4-coloring is a proper map to Fin 4, equitable when any two of
the four color classes (empty ones included) differ in size by at most 1.
-/

namespace OMA.S_mo_381907

/-- Adjacency in the wheel with hub 0 and rim cycle 1, ..., n. -/
def adj (n : ℕ) (u v : Fin (n + 1)) : Prop :=
  u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨
    (u.val ≠ 0 ∧ v.val ≠ 0 ∧ (u.val % n + 1 = v.val ∨ v.val % n + 1 = u.val)))

/-- c is a proper 4-coloring of the wheel whose color classes differ in size by at most 1. -/
def IsEquitable4 (n : ℕ) (c : Fin (n + 1) → Fin 4) : Prop :=
  (∀ u v, adj n u v → c u ≠ c v) ∧
    ∀ i j : Fin 4, (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1

theorem main : ∀ n : ℕ, 7 ≤ n → ¬ ∃ c : Fin (n + 1) → Fin 4, IsEquitable4 n c := by
  sorry

end OMA.S_mo_381907
