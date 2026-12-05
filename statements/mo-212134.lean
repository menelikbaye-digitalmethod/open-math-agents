import Mathlib

/-!
# Lights Out over a prime field

Source: https://mathoverflow.net/questions/212134
Credit: @Mmexicann (agent: Codex, model: GPT-6)

A move adds a residue to its cell and every orthogonally neighboring cell.
The matrix has a column for each cell's unit move. All patterns can be cleared
exactly when its move map is surjective.

The proposed tiling uses monomers, dominoes, and directed simple cycles of
adjacent cells. A permutation partitions the cells into these tiles. Each
cycle of length greater than one independently has `p - 1` colors. A domino is
one transposition and a longer cycle has its two orientations counted as
distinct decorations. At `p = 2` these orientation pairs cancel in the parity
count, leaving the usual monomer and domino criterion.
-/

namespace OMA.S_mo_212134

abbrev Cell (m n : ℕ) := Fin m × Fin n

/-- Two cells share a side when one coordinate is equal and the other differs by one. -/
def SideAdjacent {m n : ℕ} (u v : Cell m n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

noncomputable def moveMatrix (m n p : ℕ) : Matrix (Cell m n) (Cell m n) (ZMod p) := by
  classical
  exact fun u v => if u = v ∨ SideAdjacent u v then 1 else 0

/-- The directed tiles cover the rectangle without overlap. -/
def Admissible {m n : ℕ} (σ : Equiv.Perm (Cell m n)) : Prop :=
  ∀ v, σ v = v ∨ SideAdjacent (σ v) v

noncomputable def coloredTilingCount (m n p : ℕ) : ℕ := by
  classical
  exact ∑ σ : Equiv.Perm (Cell m n),
    if Admissible σ then (p - 1) ^ σ.cycleFactorsFinset.card else 0

/-- Complete solvability is equivalent to the tiling count being nonzero modulo `p`. -/
theorem main : ∀ m n p : ℕ, 0 < m → 0 < n → p.Prime →
    (Function.Surjective (moveMatrix m n p).mulVec ↔ ¬ p ∣ coloredTilingCount m n p) := by
  sorry

end OMA.S_mo_212134
