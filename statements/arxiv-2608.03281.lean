import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

namespace OMA.S_arxiv_2608_03281

abbrev SkewBox (outer inner : YoungDiagram) := ↥(outer.cells \ inner.cells)
abbrev Filling (outer inner : YoungDiagram) := SkewBox outer inner → Fin outer.card

def inReadingPrefix (cell last : ℕ × ℕ) : Prop :=
  cell.1 < last.1 ∨ cell.1 = last.1 ∧ last.2 ≤ cell.2

noncomputable def prefixCount {outer inner : YoungDiagram}
    (T : Filling outer inner) (last : SkewBox outer inner) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun b => inReadingPrefix b.val last.val ∧ (T b).val = i).card

def IsLittlewoodRichardsonTableau {outer inner : YoungDiagram}
    (content : YoungDiagram) (T : Filling outer inner) : Prop :=
  (∀ a b : SkewBox outer inner,
    a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a ≤ T b) ∧
  (∀ a b : SkewBox outer inner,
    a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b) ∧
  (∀ i : Fin outer.card,
    (Finset.univ.filter fun b => T b = i).card = content.rowLen i.val) ∧
  ∀ (last : SkewBox outer inner) (i : ℕ), i + 1 < outer.card →
    prefixCount T last (i + 1) ≤ prefixCount T last i

noncomputable def lr (inner content outer : YoungDiagram) : ℕ := by
  classical
  exact if inner ≤ outer ∧ inner.card + content.card = outer.card then
    (Finset.univ.filter (IsLittlewoodRichardsonTableau content : Filling outer inner → Prop)).card
    else 0

def Eligible (n : ℕ) (a b c : YoungDiagram) : Prop :=
  a.card ≤ b.card ∧ a.card + b.card = n ∧ c.card = n

def IsMaximizer (n : ℕ) (a b c : YoungDiagram) : Prop :=
  Eligible n a b c ∧
    ∀ a' b' c', Eligible n a' b' c' → lr a' b' c' ≤ lr a b c

def RemovesOnlyCorners (a b : YoungDiagram) : Prop :=
  ∀ i j : ℕ, (i, j) ∈ b → (i, j) ∉ a →
    (i + 1, j) ∉ b ∧ (i, j + 1) ∉ b

def SameUpToSymmetry (a b c a' b' c' : YoungDiagram) : Prop :=
  (c' = c ∧ ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))) ∨
    (c' = c.transpose ∧ ((a' = a.transpose ∧ b' = b.transpose) ∨
      (a' = b.transpose ∧ b' = a.transpose)))

/-- The structure and uniqueness of maximum LR coefficients, Conjecture 1.1. -/
theorem main :
    (∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c →
      a ≤ b ∧ b ≤ c ∧ RemovesOnlyCorners a b) ∧
    (∀ (n : ℕ) (a b c a' b' c' : YoungDiagram), 28 ≤ n →
      IsMaximizer n a b c → IsMaximizer n a' b' c' →
      SameUpToSymmetry a b c a' b' c') := by
  sorry

end OMA.S_arxiv_2608_03281
