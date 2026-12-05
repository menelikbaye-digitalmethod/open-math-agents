import Mathlib

/-!
# A378174: Maximum number of clues in an n X n crossword puzzle where each word is at least 4 letters long and the puzzle has 180-degree rotational symmetry and no interlock.

Source: https://oeis.org/A378174

The conjecture formalized here, in the formula section of A378174 (entry by Abigail Schnitzer,
Nov 18 2024):
  Except for n = 9, 10, 12, and 14, conjectured recursive formula is a(n) = a(n-5) + 4(n-4).
  In particular, conjectured explicit formula is a(n) = 2n floor((n+1)/5) if mod(n,5) = 3.

Conventions:
* A grid is a map `Fin n → Fin n → Bool` (rows, columns; `true` = white square, `false` =
  black square); positions outside the grid count as black.
* The rules, following the comments of the entry ("Basic American Crossword rules of:
  connectivity, 180-degree rotational symmetry", "answer length at least 4") and the linked paper
  of Isham and Schnitzer (arXiv:2611.03364: connectivity, symmetry, every letter used in both an
  across and a down clue, a clue for each maximal linear segment of white squares, minimum clue
  length 4); the name's phrase "no interlock" is read through these comments, i.e. no rule beyond
  the ones listed here:
  - symmetry: the grid is invariant under rotation by 180 degrees;
  - word length: every maximal horizontal or vertical segment of white squares has length at
    least 4 (so every white square lies in an across word and a down word of length ≥ 4);
  - connectivity: any two white squares are joined by a path of white squares, consecutive ones
    sharing an edge.
* The number of clues is the number of maximal horizontal plus vertical segments of white
  squares, counted by their first squares. `a n` is the maximum (`sSup`) of the number of clues
  over all admissible n X n grids (the all-black grid is admissible, with 0 clues).
* Numerical check: a brute-force search over symmetric grids with these rules gives
  0, 0, 0, 8, 10, 12 for n = 1..6, the DATA of the entry. (The listed DATA, from integer linear
  programming, also give a(19) = 122 = a(14) + 58, and the cited paper states a(14) = 64 and
  a(19) = 122.)
* Offset 1. The recursion is stated in ℤ for every n ≥ 6 (so that n - 5 ≥ 1) other than 9, 10,
  12 and 14; the explicit formula for every n ≥ 1 with n mod 5 = 3, with floor as natural
  number division.
-/

namespace OMA.S_oeis_a378174

/-- The square at row `i`, column `j` (`true` = white); `false` (black) outside the grid. -/
def cellAt {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < n then g ⟨i, h.1⟩ ⟨j, h.2⟩ else false

/-- `(i, j)` is the first square of a maximal horizontal segment of white squares. -/
def acrossStart {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) : Prop :=
  cellAt g i j = true ∧ (j = 0 ∨ cellAt g i (j - 1) = false)

/-- `(i, j)` is the first square of a maximal vertical segment of white squares. -/
def downStart {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) : Prop :=
  cellAt g i j = true ∧ (i = 0 ∨ cellAt g (i - 1) j = false)

instance {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) : Decidable (acrossStart g i j) := by
  unfold acrossStart; infer_instance

instance {n : ℕ} (g : Fin n → Fin n → Bool) (i j : ℕ) : Decidable (downStart g i j) := by
  unfold downStart; infer_instance

/-- The number of clues: maximal horizontal plus vertical segments of white squares. -/
def clues {n : ℕ} (g : Fin n → Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => acrossStart g p.1 p.2)).card +
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => downStart g p.1 p.2)).card

/-- Two white squares sharing an edge. -/
def adj {n : ℕ} (g : Fin n → Fin n → Bool) (p q : Fin n × Fin n) : Prop :=
  g p.1 p.2 = true ∧ g q.1 q.2 = true ∧
    ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)))

/-- The crossword rules: 180-degree symmetry, every word of length at least 4, connectivity. -/
def Admissible {n : ℕ} (g : Fin n → Fin n → Bool) : Prop :=
  (∀ i j : Fin n, g i j = g i.rev j.rev) ∧
  (∀ i j : ℕ, i < n → j < n → acrossStart g i j → ∀ k < 4, cellAt g i (j + k) = true) ∧
  (∀ i j : ℕ, i < n → j < n → downStart g i j → ∀ k < 4, cellAt g (i + k) j = true) ∧
  (∀ p q : Fin n × Fin n, g p.1 p.2 = true → g q.1 q.2 = true → Relation.ReflTransGen (adj g) p q)

/-- A378174(n): the maximum number of clues of an admissible n X n grid. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ g : Fin n → Fin n → Bool, Admissible g ∧ clues g = c}

/-- The conjectured recursion (n ≥ 6, n not 9, 10, 12, 14) and explicit formula (n mod 5 = 3). -/
theorem main :
    (∀ n : ℕ, 6 ≤ n → n ≠ 9 → n ≠ 10 → n ≠ 12 → n ≠ 14 →
      (a n : ℤ) = a (n - 5) + 4 * ((n : ℤ) - 4)) ∧
    (∀ n : ℕ, 1 ≤ n → n % 5 = 3 → a n = 2 * n * ((n + 1) / 5)) := by
  sorry

end OMA.S_oeis_a378174
