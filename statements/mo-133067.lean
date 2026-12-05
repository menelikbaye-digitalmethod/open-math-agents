import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic

/-!
# Bijection between Littlewood-Richardson tableaux and ordinary skew tableaux?

Source: https://mathoverflow.net/questions/133067

Young diagrams represent partitions. A skew diagram consists of the cells of the outer
diagram outside the inner diagram, with the inner diagram contained in the outer one.
Entries are indexed from zero, so label `i` stands for the usual entry `i + 1`.
An ordinary tableau is semistandard and has a finitely supported weight giving the
multiplicity of each label. For the Littlewood-Richardson tableau the input weight is
a partition, with row `i` giving the multiplicity of label `i`. The reading word,
read from right to left across each row and from top to bottom across rows, must
satisfy the lattice-word inequalities in every prefix. The empty prefix satisfies
the inequalities automatically.

For every input shape and weight, the theorem asks for an output skew shape and weight
and a bijection of the two tableau types.
-/

namespace OMA.S_mo_133067

abbrev SkewCells (outer inner : YoungDiagram) :=
  ↥(outer.cells \ inner.cells)

def countLabel {Cell : Type*} (cells : Finset Cell) (entry : Cell → ℕ) (i : ℕ) : ℕ :=
  (cells.filter fun cell => entry cell = i).card

def Semistandard {outer inner : YoungDiagram} (entry : SkewCells outer inner → ℕ) : Prop :=
  (∀ a b : SkewCells outer inner,
    a.val.1 = b.val.1 → a.val.2 < b.val.2 → entry a ≤ entry b) ∧
  (∀ a b : SkewCells outer inner,
    a.val.2 = b.val.2 → a.val.1 < b.val.1 → entry a < entry b)

def Tableau (outer inner : YoungDiagram) (weight : ℕ → ℕ) :=
  {entry : SkewCells outer inner → ℕ //
    Semistandard entry ∧ ∀ i, countLabel Finset.univ entry i = weight i}

def readingPrefix {outer inner : YoungDiagram} (last : SkewCells outer inner) :
    Finset (SkewCells outer inner) :=
  Finset.univ.filter fun cell =>
    cell.val.1 < last.val.1 ∨ (cell.val.1 = last.val.1 ∧ last.val.2 ≤ cell.val.2)

def LRTableau (outer inner weight : YoungDiagram) :=
  {T : Tableau outer inner weight.rowLen //
    ∀ last i, countLabel (readingPrefix last) T.val (i + 1) ≤
      countLabel (readingPrefix last) T.val i}

theorem main :
    ∀ (tau sigma rho : YoungDiagram), sigma ≤ tau →
      ∃ (outer inner : YoungDiagram) (weight : ℕ →₀ ℕ), inner ≤ outer ∧
        Nonempty (LRTableau tau sigma rho ≃ Tableau outer inner weight) := by sorry

end OMA.S_mo_133067
