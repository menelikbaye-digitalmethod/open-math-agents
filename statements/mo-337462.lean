import Mathlib

/-! # Direct sums of invertible sheaves and global sections
Source: https://mathoverflow.net/questions/337462

For the disjoint union Y of copies of Spec ℚ indexed by ℕ, and L = O_Y,
each tensor power of L is O_Y. Global sections of each power are ℕ → ℚ.
The direct sum sheaf has sections ℕ → (ℕ →₀ ℚ): on each open-and-closed
component one can choose an arbitrary finite degree support. The comparison
from the direct sum of global sections is the map below. Its failure of
surjectivity disproves commuting with global sections without a
quasi-compactness hypothesis.
-/
namespace OMA.S_mo_337462

noncomputable def comparison (s : ℕ →₀ (ℕ → ℚ)) : ℕ → (ℕ →₀ ℚ) :=
  fun n => s.mapRange (fun f => f n) rfl

theorem main : ¬ Function.Surjective comparison := by sorry
end OMA.S_mo_337462
