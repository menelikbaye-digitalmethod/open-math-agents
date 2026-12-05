import Mathlib

/-!
Source: https://mathoverflow.net/questions/514559

The "mesh" game: three piles of stones; a move takes a positive number of
stones from exactly two of the piles, so exactly one pile keeps its size.
The question asks for a closed form of the nimber `t(x, y, z)` of the position
with piles of sizes `x, y, z`, either for finite sizes or for all ordinals.
We formalize the finite case: the nimber function (Sprague–Grundy function) is
characterized by the minimal excludant rule, and we ask that it be given by the
closed form `min(x + y, x + z, y + z, ⌊(x + y + z) / 2⌋)` proposed in the
comments.
-/

namespace OMA.S_mo_514559

/-- A legal move from the position `(x, y, z)` to `(x', y', z')`: exactly one
pile keeps its size and the other two strictly decrease. -/
def IsMove (x y z x' y' z' : ℕ) : Prop :=
  (x' < x ∧ y' < y ∧ z' = z) ∨ (x' < x ∧ y' = y ∧ z' < z) ∨ (x' = x ∧ y' < y ∧ z' < z)

/-- `g` is the nimber (Sprague–Grundy) function of the mesh game on finite
piles: the value of each position is the minimal excludant of the values of
the positions reachable in one move. -/
def IsNimberFunction (g : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ x y z, (∀ x' y' z', IsMove x y z x' y' z' → g x' y' z' ≠ g x y z) ∧
    (∀ v < g x y z, ∃ x' y' z', IsMove x y z x' y' z' ∧ g x' y' z' = v)

theorem main : ∀ g : ℕ → ℕ → ℕ → ℕ, IsNimberFunction g ↔
    ∀ x y z, g x y z = min (min (x + y) (x + z)) (min (y + z) ((x + y + z) / 2)) := by
  sorry

end OMA.S_mo_514559
