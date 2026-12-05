import OMAReductions.R_mo_363120_R1
import Mathlib

/-! Three families of starts where the second player has an explicit forced route are split off.
* Top row, diagonal first move: the second player answers up and walks the token to the top left
  corner; the first player can only repeat the diagonal move.
* Start two above the diagonal, first move up or right: the second player returns to that diagonal
  until the top row, the first player is forced right into the corner and then down the right edge.
* Start (2, 2) with the diagonal first move on a board of side at least five: the second player
  completes the move to the corner (0, 0) and then uses the previous route.
The fourth hypothesis keeps every other case. -/

namespace OMA.R_mo_363120_R1_H2_R1
open OMA.S_mo_363120

/-- A start on the top row and the diagonal first move. -/
def H1 : Prop :=
  ∀ (k : ℕ) (start first : Square k), start.2.val = 2 * k →
    first.1.val + 1 = start.1.val → first.2.val + 1 = start.2.val →
    Winning k first {start, first}

/-- A start two above the diagonal and a first move up or right. -/
def H2 : Prop :=
  ∀ (k : ℕ) (start first : Square k), start.2.val = start.1.val + 2 →
    ((first.1 = start.1 ∧ first.2.val = start.2.val + 1) ∨
      (first.1.val = start.1.val + 1 ∧ first.2 = start.2)) →
    Winning k first {start, first}

/-- The start (2, 2) and the diagonal first move, when the board has side at least five. -/
def H3 : Prop :=
  ∀ (k : ℕ) (start first : Square k), 2 ≤ k → start.1.val = 2 → start.2.val = 2 →
    first.1.val = 1 → first.2.val = 1 → Winning k first {start, first}

/-- Every other case: an even start on or above the diagonal, below the top row and different
from (2, 2) for the diagonal first move, not two above the diagonal for a first move up or right. -/
def H4 : Prop :=
  ∀ (k : ℕ) (start first : Square k), Even start.1.val → Even start.2.val →
    start.1.val ≤ start.2.val → Step start first →
    (start.1.val = start.2.val → first.1.val + 1 = start.1.val) →
    (first.1.val + 1 = start.1.val → start.2.val < 2 * k ∧ ¬ (start.1.val = 2 ∧ start.2.val = 2)) →
    (first.1.val + 1 ≠ start.1.val → start.2.val ≠ start.1.val + 2) →
    Winning k first {start, first}

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_363120_R1.H2 := by
  intro h1 h2 h3 h4 k start first hx hy hle hstep hdiag
  have hbound := start.2.isLt
  by_cases hd : first.1.val + 1 = start.1.val
  · -- the diagonal first move
    have hd2 : first.2.val + 1 = start.2.val := by
      rcases hstep with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
      · exact b
      · have : first.1.val = start.1.val := by rw [a]
        omega
      · omega
    by_cases htop : start.2.val = 2 * k
    · exact h1 k start first htop hd hd2
    · by_cases h22 : start.1.val = 2 ∧ start.2.val = 2
      · exact h3 k start first (by omega) h22.1 h22.2 (by omega) (by omega)
      · exact h4 k start first hx hy hle hstep hdiag (fun _ => ⟨by omega, h22⟩) (fun h => absurd hd h)
  · -- a first move up or right
    have hur : (first.1 = start.1 ∧ first.2.val = start.2.val + 1) ∨
        (first.1.val = start.1.val + 1 ∧ first.2 = start.2) := by
      rcases hstep with ⟨a, _⟩ | h | h
      · exact absurd a hd
      · exact Or.inl h
      · exact Or.inr h
    by_cases h2above : start.2.val = start.1.val + 2
    · exact h2 k start first h2above hur
    · exact h4 k start first hx hy hle hstep hdiag (fun h => absurd h hd) (fun _ => h2above)

end OMA.R_mo_363120_R1_H2_R1
