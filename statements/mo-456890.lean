import Mathlib

/-!
# A formal inquiry of geometric-problem solving

Source: https://mathoverflow.net/questions/456890
Credit: @pankajarm

What is stated: the answer to question (i) is no in general. There is a finite set L of lines in
the real plane for which the sequence of iterates of the operator phi (take all intersection
points of pairs of distinct lines, then all lines joining pairs of distinct such points) is not
eventually constant: there is no K with phi^k(L) = phi^K(L) for all k ≥ K.
Reading choices: the plane is ℝ × ℝ and a line is a subset of the form a x + b y = c with
(a, b) nonzero (`IsLine`). `pts L` is the asker's X^*(L), the union of the intersections of pairs
of distinct lines of L; `lns E` is the asker's L^*(E), the set of lines joining two distinct
points of E (the asker writes x, y in X there, which is read as x, y in E); `phi` is their
composite, as in the question. Eventually constant is read as constant from some index on.
Asks left out: question (ii), on recovering the angles from the polygon angle-sum constraints.
How it is settled: refuted in the proof file by the five lines y = 0, y = 1, y = 2, x = 0, x = 1;
the iterates stay finite but contain the vertical line x = i for every positive integer i from
some stage on.
-/

namespace OMA.S_mo_456890

/-- A line in the real plane. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l = {p | a * p.1 + b * p.2 = c}

/-- All intersection points of pairs of distinct lines of `L`. -/
def pts (L : Set (Set (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  {p | ∃ l₁ ∈ L, ∃ l₂ ∈ L, l₁ ≠ l₂ ∧ p ∈ l₁ ∧ p ∈ l₂}

/-- All lines joining two distinct points of `E`. -/
def lns (E : Set (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  {l | IsLine l ∧ ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ x ∈ l ∧ y ∈ l}

/-- The operator of the question. -/
def phi (L : Set (Set (ℝ × ℝ))) : Set (Set (ℝ × ℝ)) := lns (pts L)

theorem main : ∃ L : Set (Set (ℝ × ℝ)), L.Finite ∧ (∀ l ∈ L, IsLine l) ∧
    ¬ ∃ K : ℕ, ∀ k ≥ K, phi^[k] L = phi^[K] L := by sorry

end OMA.S_mo_456890
