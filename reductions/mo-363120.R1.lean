import OMAStatements.S_mo_363120
import Mathlib

/-! Reduction by the diagonal symmetry of the board. Swapping the two coordinates exchanges the
moves up and right and keeps the diagonal move, so only starts on or above the diagonal are needed.
On the diagonal, a first move up or right is separated from the diagonal first move: there the
second player returns to the diagonal after every move and the first player is stuck in the
top right corner. -/

namespace OMA.R_mo_363120_R1
open OMA.S_mo_363120

/-- From a start on the diagonal, after a first move up or right, the second player wins. -/
def H1 : Prop :=
  ∀ (k : ℕ) (start first : Square k), start.1.val = start.2.val →
    ((first.1 = start.1 ∧ first.2.val = start.2.val + 1) ∨
      (first.1.val = start.1.val + 1 ∧ first.2 = start.2)) →
    Winning k first {start, first}

/-- The remaining cases up to symmetry: an even start above the diagonal with any first move,
or an even start on the diagonal with the diagonal first move. -/
def H2 : Prop :=
  ∀ (k : ℕ) (start first : Square k), Even start.1.val → Even start.2.val →
    start.1.val ≤ start.2.val → Step start first →
    (start.1.val = start.2.val → first.1.val + 1 = start.1.val) →
    Winning k first {start, first}

theorem step_swap {k : ℕ} {p q : Square k} (h : Step p q) : Step p.swap q.swap := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

theorem winning_swap {k : ℕ} {p : Square k} {V : Finset (Square k)} (h : Winning k p V) :
    Winning k p.swap (V.image Prod.swap) := by
  induction h with
  | @step p q V move fresh _ ih =>
    refine Winning.step (q := q.swap) (step_swap move) ?_ ?_
    · intro hq
      obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
      have hxe : x = q := Prod.swap_injective hxq
      exact fresh (hxe ▸ hx)
    · intro r hr hrf
      have hr' : Step q r.swap := by
        have := step_swap hr
        simpa using this
      have hfresh : r.swap ∉ insert q V := by
        intro hmem
        apply hrf
        rcases Finset.mem_insert.mp hmem with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← h1, Prod.swap_swap]))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨r.swap, h1, Prod.swap_swap r⟩))
      have hw := ih r.swap hr' hfresh
      simpa [Finset.image_insert] using hw

theorem main : H1 → H2 → type_of% @OMA.S_mo_363120.main := by
  intro h1 h2 k start hx hy first hstep _
  rcases lt_trichotomy start.1.val start.2.val with hlt | heq | hgt
  · exact h2 k start first hx hy hlt.le hstep (fun h => absurd h hlt.ne)
  · rcases hstep with ⟨a, b⟩ | hur
    · exact h2 k start first hx hy heq.le (Or.inl ⟨a, b⟩) (fun _ => a)
    · exact h1 k start first heq hur
  · have hs := step_swap hstep
    have hw := h2 k start.swap first.swap hy hx hgt.le hs (fun h => absurd h hgt.ne)
    have hb := winning_swap hw
    simpa [Finset.image_insert] using hb

end OMA.R_mo_363120_R1
