import Mathlib

/-!
# A variant of the Motzkin-Rabin theorem with exactly two points

Source: https://mathoverflow.net/questions/307711 (asked on MathOverflow)

The Motzkin-Rabin theorem says: if `A` and `B` are finite disjoint sets of points in the plane
and `A ∪ B` is noncollinear, then there is a line that contains at least two points from one of
the sets and no points from the other set. The question: if the hypothesis is strengthened to
both `A` and `B` being noncollinear, can the conclusion be strengthened from at least two points
to exactly two points?

Formalization notes:
* Points are elements of `ℝ × ℝ`. A line is the zero set of `a x + b y - c` with
  `a ≠ 0 ∨ b ≠ 0`.
* A finite set is collinear when all of its points lie on one line.
* `main` states that the answer is yes: for disjoint noncollinear finite `A`, `B` there is a line
  containing exactly two points of one of the sets and no point of the other.
-/

namespace OMA.S_mo_307711

/-- The point `p` lies on the line `a x + b y = c`. -/
def OnLine (a b c : ℝ) (p : ℝ × ℝ) : Prop := a * p.1 + b * p.2 = c

/-- All points of `S` lie on one line. -/
def Coll (S : Finset (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ S, OnLine a b c p

/-- The line `a x + b y = c` contains exactly two points of `S`. -/
def ExactlyTwo (S : Finset (ℝ × ℝ)) (a b c : ℝ) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ OnLine a b c p ∧ OnLine a b c q ∧
    ∀ r ∈ S, OnLine a b c r → r = p ∨ r = q

/-- Claim: for disjoint finite noncollinear `A`, `B` some line contains exactly two points of one
of the sets and no point of the other. -/
theorem main : ∀ A B : Finset (ℝ × ℝ), Disjoint A B → ¬ Coll A → ¬ Coll B →
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ((ExactlyTwo A a b c ∧ ∀ r ∈ B, ¬ OnLine a b c r) ∨
        (ExactlyTwo B a b c ∧ ∀ r ∈ A, ¬ OnLine a b c r)) := by
  sorry

end OMA.S_mo_307711
