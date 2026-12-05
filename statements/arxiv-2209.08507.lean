import Mathlib

/-!
# Steady square-free words are bifurcate

Source: https://arxiv.org/abs/2209.08507, Theorem 3 (Michał Dębski, Jarosław
Grytczuk and Bartłomiej Pawlik, Extensions and reductions of square-free words).

A word is square-free if it has no factor of the form XX with X nonempty. A
square-free word is steady if it stays square-free after the deletion of any
single letter. A square-free word over an alphabet A is bifurcate over A if at
every one of its positions (before the first letter, between two consecutive
letters, or after the last letter) some letter of A can be inserted so that the
result is still square-free. The paper proves that over a fixed alphabet with at
least three letters every steady word is bifurcate.

Words are lists; the alphabet is a finite set `A`. Position `i` (with
`0 ≤ i ≤ length`) is filled by the word `w.take i ++ x :: w.drop i`.
-/

namespace OMA.S_arxiv_2209_08507

/-- `w` has no factor `X X` with `X` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ¬ ∃ u x v : List α, x ≠ [] ∧ w = u ++ x ++ x ++ v

/-- `w` is square-free and stays square-free after deleting any single letter. -/
def Steady {α : Type} (w : List α) : Prop :=
  SquareFree w ∧ ∀ i < w.length, SquareFree (w.eraseIdx i)

/-- `w` is square-free and at every position some letter of `A` can be inserted
keeping it square-free. -/
def Bifurcate {α : Type} (A : Finset α) (w : List α) : Prop :=
  SquareFree w ∧ ∀ i ≤ w.length, ∃ x ∈ A, SquareFree (w.take i ++ x :: w.drop i)

theorem main : ∀ (α : Type) (A : Finset α), 3 ≤ A.card →
    ∀ w : List α, (∀ a ∈ w, a ∈ A) → Steady w → Bifurcate A w := by
  sorry

end OMA.S_arxiv_2209_08507
